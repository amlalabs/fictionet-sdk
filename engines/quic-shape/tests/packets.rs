use fictionet_core::{Piece, Time};
use fictionet_engine_quic_shape::stream::{control::SendLimits, send::SendBuffer};
use fictionet_engine_quic_shape::testing::Mask;
use fictionet_engine_quic_shape::*;

type Conn = Connection<Mask>;

fn config(role: Role, local: u8, peer: u8) -> Config {
    Config {
        role,
        local_cid: [local; CID],
        local_cid_len: 8,
        peer_cid: [peer; CID],
        peer_cid_len: 8,
        local_max_ack_delay: 25,
        peer_max_ack_delay: 25,
        ack_delay_exponent: 3,
        idle_timeout: 30_000,
        active_cid_limit: 4,
        peer_bidi_limit: 4,
        peer_uni_limit: 4,
        local_bidi_limit: 4,
        local_uni_limit: 4,
        max_data_local: 1 << 20,
        max_data_peer: 1 << 20,
        max_stream_data_local: 1 << 16,
        max_stream_data_peer: 1 << 16,
        send_limits: SendLimits {
            slots: 16,
            bytes: 65536,
            segment: 16384,
            backing: 65536,
        },
        key_limit: 1 << 23,
        integrity_limit: 1 << 23,
    }
}

/// A client and a server whose 1-RTT keys match.
fn pair() -> (Conn, Conn) {
    pair_with_client(|_| {})
}

/// `pair`, with the client's configuration adjusted before it starts.
fn pair_with_client(adjust: impl FnOnce(&mut Config)) -> (Conn, Conn) {
    let mut client_config = config(Role::Client, 1, 2);
    adjust(&mut client_config);
    let client = Conn::new(
        &client_config,
        Mask { key: [5; 16] },
        [9; NONCE],
        Mask { key: [3; 16] },
        [7; NONCE],
    )
    .unwrap();
    let server = Conn::new(
        &config(Role::Server, 2, 1),
        Mask { key: [3; 16] },
        [7; NONCE],
        Mask { key: [5; 16] },
        [9; NONCE],
    )
    .unwrap();
    (client, server)
}

fn data(len: usize) -> Vec<u8> {
    (0..len).map(|i| (i % 251) as u8).collect()
}

fn send(conn: &mut Conn, row: usize, bytes: &[u8]) -> Vec<u8> {
    send_at(conn, row, bytes, Time(10))
}

fn send_at(conn: &mut Conn, row: usize, bytes: &[u8], now: Time) -> Vec<u8> {
    let mut packet = vec![0u8; 1452];
    match conn.send_stream(&mut packet, row, bytes, false, now) {
        Ok(total) => {
            packet.truncate(total);
            packet
        }
        Err(_) => panic!("send refused"),
    }
}

fn ack_frame(largest: u64, first: u64, ranges: &[(u64, u64)]) -> Vec<u8> {
    let mut buf = vec![0u8; 16 + 16 * ranges.len()];
    buf[0] = 0x02;
    let mut at = write_varint(&mut buf, 1, largest);
    at = write_varint(&mut buf, at, 0);
    at = write_varint(&mut buf, at, ranges.len() as u64);
    at = write_varint(&mut buf, at, first);
    for &(gap, len) in ranges {
        at = write_varint(&mut buf, at, gap);
        at = write_varint(&mut buf, at, len);
    }
    buf.truncate(at);
    buf
}

fn protected_frames(sender: &mut Conn, number: u8, frames: &[u8]) -> Vec<u8> {
    let row = sender.peer_ids.selected;
    let cid_len = usize::from(sender.peer_ids.length[row]);
    let pn_offset = 1 + cid_len;
    let header = pn_offset + 1;
    let payload = frames.len().max(3);
    let mut packet = vec![0; header + payload + TAG];
    packet[0] = 0x40;
    packet[1..pn_offset].copy_from_slice(&sender.peer_ids.id[row][..cid_len]);
    packet[pn_offset] = number;
    packet[header..header + frames.len()].copy_from_slice(frames);
    assert!(matches!(
        seal_packet(
            sender.application_write.as_mut().unwrap(),
            &mut packet,
            pn_offset,
            1,
            payload,
            u64::from(number),
        ),
        Sealed::Done
    ));
    packet
}

#[test]
fn partial_ack_keeps_pto_anchored_to_the_last_send() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let mut output = [0u8; 1452];
    for time in [10, 20] {
        assert!(
            client
                .send_stream(&mut output, row, &[7], false, Time(time))
                .is_ok()
        );
    }
    // RFC 9002 sections 5.3 and 6.2.1 before any sample: smoothed_rtt 333,
    // rttvar 167, PTO 333 + 4 * 167 + max_ack_delay 25 = 1026 after the last
    // send at 20.
    assert_eq!(client.timers.deadline(LOSS_TIMER), Some(Time(1046)));
    let mut packet = protected_frames(&mut server, 0, &ack_frame(0, 0, &[]));
    let receipt = client.receive(&mut packet, Time(100)).ok().unwrap();
    assert_eq!(receipt.summary.acked, 1);
    assert_eq!(receipt.summary.lost, 0);
    // The ACK newly acknowledges its largest packet, sent at 10: the first
    // sample is 90, so smoothed_rtt 90 and rttvar 45 (section 5.3), and the
    // PTO is 90 + 4 * 45 + 25 = 295, still from the last send at 20.
    assert_eq!(client.recovery.rtt.latest_rtt(), Some(90));
    assert_eq!(client.recovery.timer_set, 100);
    assert_eq!(client.timers.deadline(LOSS_TIMER), Some(Time(315)));
    assert_eq!(client.timers.deadline(IDLE_TIMER), Some(Time(30_100)));

    let mut packet = protected_frames(&mut server, 1, &ack_frame(1, 0, &[]));
    assert!(client.receive(&mut packet, Time(101)).is_ok());
    assert_eq!(client.timers.deadline(LOSS_TIMER), None);
}

#[test]
fn time_threshold_takes_priority_over_pto_even_after_another_send() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let mut output = [0u8; 1452];
    for time in [10, 20, 30] {
        assert!(
            client
                .send_stream(&mut output, row, &[7], false, Time(time))
                .is_ok()
        );
    }
    assert_eq!(client.timers.deadline(LOSS_TIMER), Some(Time(1056)));
    let mut packet = protected_frames(&mut server, 0, &ack_frame(1, 0, &[]));
    let receipt = client.receive(&mut packet, Time(200)).ok().unwrap();
    // Packet 1, sent at 20, gives the first sample, 180: the time threshold
    // is nine eighths of it, 202.5, rounded up to 203 (RFC 9002 section 6.1.2).
    // Packet 0, sent at 10, is not yet that old, so its loss time 213 is the
    // timer (Appendix A.8).
    assert_eq!(receipt.summary.lost, 0);
    assert!(client.application.sent_outstanding[client.application.slot(0)]);
    assert_eq!(client.timers.deadline(LOSS_TIMER), Some(Time(213)));

    assert!(
        client
            .send_stream(&mut output, row, &[7], false, Time(205))
            .is_ok()
    );
    assert_eq!(client.timers.deadline(LOSS_TIMER), Some(Time(213)));
    // A repeated ACK of packet 1 acknowledges nothing new, so the estimates
    // stay (Appendix A.7), and at 213 packet 0 meets the time threshold.
    let mut packet = protected_frames(&mut server, 1, &ack_frame(1, 0, &[]));
    let receipt = client.receive(&mut packet, Time(213)).ok().unwrap();
    assert_eq!(receipt.summary.acked, 0);
    assert_eq!(receipt.summary.lost, 1);
    assert_eq!(client.recovery.timer_set, 213);
    assert!(!client.application.sent_outstanding[client.application.slot(0)]);
    // The PTO, from the last send at 205: 180 + 4 * 90 + 25 = 565.
    assert_eq!(client.timers.deadline(LOSS_TIMER), Some(Time(770)));
}

#[test]
fn recording_refuses_full_exhausted_and_overflowing_sends() {
    let mut space = PacketSpace::new();
    for number in 0..SENT_SLOTS as u64 {
        assert_eq!(
            space.record_sent(number, number + 1, NO_STREAM, number),
            Some(number)
        );
    }
    let flight = space.in_flight;
    assert_eq!(space.record_sent(999, 15, 0, 0), None);
    assert_eq!(space.in_flight, flight);
    assert_eq!(
        (space.base, space.head, space.len, space.next),
        (0, 0, SENT_SLOTS, SENT_SLOTS as u64)
    );
    for (row, _) in space.sent_time.iter().enumerate() {
        assert_eq!(space.sent_time[row], row as u64);
        assert_eq!(space.sent_bytes[row], row as u64 + 1);
        assert_eq!(space.sent_stream[row], NO_STREAM);
        assert_eq!(space.sent_offset[row], row as u64);
        assert!(space.sent_outstanding[row]);
        assert!(!space.sent_acknowledged[row]);
    }

    let mut space = PacketSpace::new();
    space.next = PN_LIMIT - 2;
    space.base = space.next;
    assert_eq!(space.record_sent(10, 1, NO_STREAM, 0), Some(PN_LIMIT - 2));
    assert_eq!(space.record_sent(11, 1, NO_STREAM, 0), None);
    assert_eq!(
        (space.next, space.len, space.in_flight),
        (PN_LIMIT - 1, 1, 1)
    );
    assert_eq!(space.sent_time[space.head], 10);

    let mut space = PacketSpace::new();
    assert_eq!(space.record_sent(10, u64::MAX - 1, NO_STREAM, 0), Some(0));
    assert_eq!(space.record_sent(11, 2, NO_STREAM, 0), None);
    assert_eq!(
        (space.next, space.len, space.in_flight),
        (1, 1, u64::MAX - 1)
    );
    assert_eq!(space.record_sent(12, 1, NO_STREAM, 0), Some(1));
    assert_eq!(space.in_flight, u64::MAX);
}

#[test]
fn protected_send_checks_actual_flight_charge_before_writing() {
    let (mut client, _) = pair();
    let row = client.streams.open_local(0).unwrap();
    let mut packet = [0xabu8; 1452];
    let packet_bytes = 1 + 8 + 1 + 3 + 1 + TAG;
    let flight = u64::MAX - packet_bytes as u64 + 1;
    assert_eq!(
        client.application.record_sent(1, flight, NO_STREAM, 0),
        Some(0)
    );
    assert!(matches!(
        client.send_stream(&mut packet, row, &[9], false, Time(2)),
        Err(SendRefusal::Tracking)
    ));
    assert_eq!(packet, [0xab; 1452]);
    assert_eq!(client.application.in_flight, flight);
    assert_eq!(client.application.next, 1);
    assert_eq!(client.application.len, 1);
    assert_eq!(client.streams.send_next[row], 0);
    assert_eq!(client.application_write.as_ref().unwrap().packets, 0);

    client.application.sent_bytes[0] -= 1;
    client.application.in_flight -= 1;
    assert_eq!(
        client
            .send_stream(&mut packet, row, &[9], false, Time(2))
            .ok(),
        Some(packet_bytes)
    );
    assert_eq!(client.application.in_flight, u64::MAX);
}

#[test]
fn protected_stream_uses_the_shortest_frame_header() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let mut packet = [0u8; 128];
    let header_bytes = 1 + 8 + 1;
    let bytes = [0x31; 64];

    let first = client
        .send_stream(&mut packet, row, &bytes, false, Time(10))
        .ok()
        .unwrap();
    assert_eq!(first, header_bytes + 4 + bytes.len() + TAG);
    assert!(server.receive(&mut packet[..first], Time(10)).is_ok());
    assert_eq!(
        &packet[header_bytes..header_bytes + 4],
        &[0x0a, 0, 0x40, 64]
    );
    assert_eq!(&packet[header_bytes + 4..first - TAG], &bytes);

    let last = client
        .send_stream(&mut packet, row, &[], true, Time(11))
        .ok()
        .unwrap();
    assert_eq!(last, header_bytes + 5 + TAG);
    assert!(server.receive(&mut packet[..last], Time(11)).is_ok());
    assert_eq!(&packet[header_bytes..last - TAG], &[0x0f, 0, 0x40, 64, 0]);
    assert_eq!(client.application.in_flight, (first + last) as u64);
}

struct OwnedRecovery<'a> {
    sends: SendBuffer<&'a [u8]>,
    row: usize,
    verdicts: Vec<StreamRecovery>,
}

impl<'a> OwnedRecovery<'a> {
    fn new(row: usize, bytes: &'a [u8]) -> Self {
        let mut sends = SendBuffer::new(SendLimits {
            slots: 1,
            bytes: bytes.len(),
            segment: bytes.len(),
            backing: bytes.len(),
        })
        .unwrap();
        sends.write(Piece::new(bytes)).unwrap();
        Self {
            sends,
            row,
            verdicts: Vec::new(),
        }
    }
}

impl StreamRecoverySink for OwnedRecovery<'_> {
    fn stream_recovery(&mut self, verdict: StreamRecovery) {
        assert_eq!(verdict.stream_row, self.row);
        if verdict.verdict == StreamVerdict::Acknowledged {
            self.sends
                .acknowledge(verdict.offset_bytes, verdict.length_bytes);
        }
        self.verdicts.push(verdict);
    }
}

#[test]
fn protected_ack_settles_owned_bytes_before_repair_selection() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let bytes = &[17_u8, 34, 51, 68];
    let mut recovery = OwnedRecovery::new(row, bytes);
    let _ = send(&mut client, row, &bytes[..2]);
    // Sent late enough that the RTT sample of its ACK (100 ms, RFC 9002
    // section 5.1) puts the first packet past the time threshold.
    let _ = send_at(&mut client, row, &bytes[2..], Time(900));

    let mut packet = protected_frames(&mut server, 0, &ack_frame(1, 0, &[]));
    let Ok(received) = client.receive_with_recovery(&mut packet, Time(1000), &mut recovery) else {
        panic!("protected ACK refused");
    };
    assert_eq!(received.summary.acked, 1);
    assert_eq!(received.summary.lost, 1);
    // The lost head and the acknowledged record preserve their ring slots.
    assert_eq!(client.application.len, 2);
    assert_eq!(client.application.base, 0);
    assert!(!client.application.sent_outstanding[client.application.slot(0)]);
    assert!(client.application.sent_acknowledged[client.application.slot(1)]);
    assert_eq!(
        recovery.verdicts,
        [
            StreamRecovery {
                packet_number: 0,
                stream_row: row,
                offset_bytes: 0,
                length_bytes: 2,
                fin: false,
                verdict: StreamVerdict::Lost,
            },
            StreamRecovery {
                packet_number: 1,
                stream_row: row,
                offset_bytes: 2,
                length_bytes: 2,
                fin: false,
                verdict: StreamVerdict::Acknowledged,
            },
        ]
    );
    let (offset, repair) = recovery.sends.repair_next(0, 4, 4).unwrap();
    assert_eq!(offset, 0);
    assert_eq!(repair, &bytes[..2]);
    assert_eq!(repair.as_ptr(), bytes.as_ptr());

    let mut packet = [0_u8; 1452];
    let loss = recovery.verdicts[0];
    let Ok(sent) = client.send_stream_repair(&mut packet, &recovery.sends, &loss, 0, Time(1000))
    else {
        panic!("repair send refused");
    };
    assert_eq!(sent.next_offset_bytes, 2);
    assert_eq!(client.streams.send_next[row], 4);
    assert_eq!(client.streams.send_high[row], 4);
    assert_eq!(client.streams.data_sent, 4);
    let Ok(repaired) = server.receive(&mut packet[..sent.packet_bytes], Time(1001)) else {
        panic!("protected repair refused");
    };
    assert_eq!(repaired.summary.stream_bytes, 2);
    let slot = client.application.slot(2);
    assert_eq!(client.application.sent_offset[slot], 0);
    assert_eq!(client.application.sent_stream_bytes[slot], 2);

    let mut ack = protected_frames(&mut server, 1, &ack_frame(2, 0, &[]));
    assert!(
        client
            .receive_with_recovery(&mut ack, Time(1002), &mut recovery)
            .is_ok()
    );
    let mut packet = [0_u8; 128];
    assert!(matches!(
        client.send_stream_repair(&mut packet, &recovery.sends, &loss, 0, Time(1003)),
        Err(SendRefusal::Blocked)
    ));
    assert_eq!(packet, [0; 128]);

    let _ = send(&mut client, row, b"new");
    let slot = client.application.slot(3);
    assert_eq!(client.application.sent_offset[slot], 4);
}

#[test]
fn protected_ack_in_rejected_packet_does_not_reach_send_owners() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let bytes = &[17_u8, 34, 51, 68];
    let mut recovery = OwnedRecovery::new(row, bytes);
    let _ = send(&mut client, row, bytes);

    let mut frames = ack_frame(0, 0, &[]);
    frames.push(0xff);
    let mut packet = protected_frames(&mut server, 0, &frames);
    assert!(matches!(
        client.receive_with_recovery(&mut packet, Time(20), &mut recovery),
        Err(ReceiveError::Close(Error::FrameEncoding))
    ));
    assert!(recovery.verdicts.is_empty());
    // The ACK frame's RTT sample and timer reset are not kept either.
    assert_eq!(client.recovery.rtt.latest_rtt(), None);
    assert_eq!(client.recovery.timer_set, 10);
    assert_eq!(recovery.sends.repair(0, 4, 4), bytes);
    assert!(client.application.sent_outstanding[0]);
}

#[test]
fn protected_repair_resumes_after_the_packet_budget_and_keeps_the_final_offset() {
    let bytes = b"abcdefghijkl";
    // The peer's MAX_DATA allows exactly these bytes, so a repair can use
    // no new credit.
    let (mut client, mut server) = pair_with_client(|c| c.max_data_peer = bytes.len() as u64);
    let row = client.streams.open_local(0).unwrap();
    let mut recovery = OwnedRecovery::new(row, bytes);
    let mut packet = [0_u8; 1452];
    assert!(
        client
            .send_stream(&mut packet, row, bytes, true, Time(1))
            .is_ok()
    );
    assert_eq!(
        client.application.record_sent(900, 30, NO_STREAM, 0),
        Some(1)
    );

    let mut ack = protected_frames(&mut server, 0, &ack_frame(1, 0, &[]));
    assert!(
        client
            .receive_with_recovery(&mut ack, Time(1000), &mut recovery)
            .is_ok()
    );
    let loss = recovery.verdicts[0];
    assert_eq!(loss.verdict, StreamVerdict::Lost);
    let mut small = [0_u8; 1 + 8 + 1 + STREAM_OVERHEAD + TAG + 4];
    let Ok(first) = client.send_stream_repair(&mut small, &recovery.sends, &loss, 0, Time(1000))
    else {
        panic!("first repair refused");
    };
    assert_eq!(first.next_offset_bytes, 4);
    let slot = client.application.slot(2);
    assert!(!client.application.sent_fin[slot]);
    assert!(client.streams.send_fin_pending[row]);
    assert!(
        server
            .receive(&mut small[..first.packet_bytes], Time(1001))
            .is_ok()
    );

    let Ok(last) = client.send_stream_repair(
        &mut packet,
        &recovery.sends,
        &loss,
        first.next_offset_bytes,
        Time(1000),
    ) else {
        panic!("remaining repair refused");
    };
    assert_eq!(last.next_offset_bytes, 12);
    let slot = client.application.slot(3);
    assert!(client.application.sent_fin[slot]);
    assert!(!client.streams.send_fin_pending[row]);
    assert!(
        server
            .receive(&mut packet[..last.packet_bytes], Time(1001))
            .is_ok()
    );
    let peer_row = server.streams.find(0);
    assert_eq!(server.streams.final_size[peer_row], 12);
    assert_eq!(client.streams.data_sent, 12);
}

#[test]
fn later_ack_in_same_packet_comes_before_loss_detection() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let bytes = &[17_u8, 34, 51, 68];
    let mut recovery = OwnedRecovery::new(row, bytes);
    let _ = send(&mut client, row, &bytes[..2]);
    let _ = send_at(&mut client, row, &bytes[2..], Time(900));

    let mut frames = ack_frame(1, 0, &[]);
    frames.extend(ack_frame(0, 0, &[]));
    let mut packet = protected_frames(&mut server, 0, &frames);
    let Ok(received) = client.receive_with_recovery(&mut packet, Time(1000), &mut recovery) else {
        panic!("protected ACKs refused");
    };
    assert_eq!(received.summary.ranges, 2);
    // The first frame alone would leave packet 0 past the time threshold
    // (sample 100, threshold 112). Losses are detected after every frame of
    // the packet (RFC 9002 Appendix A.7), and by then the second frame has
    // acknowledged packet 0, so nothing is lost (`LossAllowed`).
    assert_eq!(received.summary.lost, 0);
    assert_eq!(recovery.verdicts.len(), 2);
    for (packet_number, event) in recovery.verdicts.iter().enumerate() {
        assert_eq!(event.packet_number, packet_number as u64);
        assert_eq!(event.verdict, StreamVerdict::Acknowledged);
    }
    assert!(recovery.sends.room());
    assert!(recovery.sends.repair_next(0, 4, 4).is_none());
    assert_eq!(client.application.len, 0);
    assert_eq!(client.application.in_flight, 0);
}

#[test]
fn late_ack_in_a_separate_packet_settles_owned_bytes_once() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let mut recovery = OwnedRecovery::new(row, b"abcd");
    let _ = send(&mut client, row, b"ab");
    let mut packet = [0; 128];
    assert!(
        client
            .send_stream(&mut packet, row, b"cd", true, Time(900))
            .is_ok()
    );
    let mut packets = [
        protected_frames(&mut server, 0, &ack_frame(1, 0, &[])),
        protected_frames(&mut server, 1, &ack_frame(0, 0, &[])),
        protected_frames(&mut server, 2, &ack_frame(0, 0, &[])),
    ];
    let Ok(first) = client.receive_with_recovery(&mut packets[0], Time(1000), &mut recovery) else {
        panic!("ACK refused");
    };
    assert_eq!(first.summary.lost, 1);
    assert!(client.streams.send_fin_acknowledged[row]);
    assert_eq!(recovery.verdicts[0].verdict, StreamVerdict::Lost);
    assert_eq!(recovery.sends.repair(0, 4, 4), b"ab");
    assert_eq!(client.application.in_flight, 0);
    for (index, packet) in packets[1..].iter_mut().enumerate() {
        let Ok(ack) =
            client.receive_with_recovery(packet, Time(1001 + index as u64), &mut recovery)
        else {
            panic!("late ACK refused");
        };
        assert_eq!(ack.summary.acked, u64::from(index == 0));
        assert_eq!(ack.summary.lost, 0);
        assert_eq!(client.application.in_flight, 0);
        assert_eq!(client.application.base, 2);
        assert_eq!(client.application.len, 0);
        assert_eq!(recovery.verdicts.len(), 3);
        assert_eq!(recovery.verdicts[2].packet_number, 0);
        assert_eq!(recovery.verdicts[2].verdict, StreamVerdict::Acknowledged);
        assert!(recovery.sends.repair_next(0, 4, 4).is_none());
    }
}

#[test]
fn only_a_successful_send_under_pressure_reclaims_a_lost_slot() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let bytes = [b'x'; SENT_SLOTS];
    let mut recovery = OwnedRecovery::new(row, &bytes);
    // The last packet goes out late, so its ACK's RTT sample (100 ms) puts
    // the two packets below the packet threshold past the time threshold.
    for (index, byte) in bytes.iter().enumerate() {
        let now = if index + 1 == SENT_SLOTS { 900 } else { 10 };
        let _ = send_at(&mut client, row, std::slice::from_ref(byte), Time(now));
    }
    let mut packet = [0; 128];
    assert!(matches!(
        client.send_stream(&mut packet, row, b"y", false, Time(901)),
        Err(SendRefusal::Tracking)
    ));
    assert_eq!(packet, [0; 128]);
    let top = SENT_SLOTS as u64 - 1;
    let mut ack = protected_frames(&mut server, 0, &ack_frame(top, 0, &[]));
    assert!(
        client
            .receive_with_recovery(&mut ack, Time(1000), &mut recovery)
            .is_ok()
    );
    let loss = recovery.verdicts[0];
    assert_eq!(loss.packet_number, 0);
    assert_eq!(loss.verdict, StreamVerdict::Lost);
    assert!(matches!(
        client.send_stream(&mut [], row, b"x", false, Time(1001)),
        Err(SendRefusal::NoRoom)
    ));
    assert_eq!(client.application.base, 0);
    assert_eq!(client.application.len, SENT_SLOTS);
    let Ok(repaired) =
        client.send_stream_repair(&mut packet, &recovery.sends, &loss, 0, Time(1002))
    else {
        panic!("repair could not reclaim tracking room");
    };
    assert_eq!(repaired.next_offset_bytes, 1);
    assert_eq!(client.application.base, 1);
    assert_eq!(client.application.slot(top + 1), 0);
    let flight = client.application.in_flight;
    let mut late = protected_frames(&mut server, 1, &ack_frame(0, 0, &[]));
    assert!(
        client
            .receive_with_recovery(&mut late, Time(1003), &mut recovery)
            .is_ok()
    );
    assert_eq!(client.application.in_flight, flight);
    assert!(client.application.sent_outstanding[0]);
    assert_eq!(recovery.verdicts.len(), SENT_SLOTS);
    assert_eq!(recovery.sends.repair(0, 1, 1), b"x");
}

#[test]
fn sizes() {
    println!("connection_bytes={}", std::mem::size_of::<Conn>());
    println!("packet_space_bytes={}", std::mem::size_of::<PacketSpace>());
    println!("streams_bytes={}", std::mem::size_of::<Streams>());
    println!("peer_ids_bytes={}", std::mem::size_of::<PeerIds>());
    println!(
        "timers_bytes={}",
        std::mem::size_of::<fictionet_core::TimerTable<TIMER_ROWS>>()
    );
    println!(
        "rtt_bytes={}",
        std::mem::size_of::<fictionet_core::rtt::quic::Quic>()
    );
    println!("keys_bytes={}", std::mem::size_of::<Keys<Mask>>());
}

#[test]
fn varints_round_trip_at_every_length() {
    for value in [
        0u64,
        63,
        64,
        16383,
        16384,
        (1 << 30) - 1,
        1 << 30,
        (1 << 62) - 1,
    ] {
        let mut buf = [0u8; 8];
        let end = write_varint(&mut buf, 0, value);
        assert_eq!(end, varint_len(value));
        assert_eq!(read_varint(&buf, 0), Some((value, end)));
        assert_eq!(read_varint(&buf[..end - 1], 0), None);
    }
}

#[test]
fn stream_data_reaches_the_peer_once() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let bytes = data(1000);
    let mut packet = send(&mut client, row, &bytes);
    let copy = packet.clone();
    let received = match server.receive(&mut packet, Time(20)) {
        Ok(r) => r,
        Err(_) => panic!("receive"),
    };
    assert_eq!(received.number, 0);
    assert_eq!(received.summary.stream_bytes, 1000);
    assert!(received.summary.eliciting);
    let start = packet.len() - 16 - 1000;
    assert_eq!(&packet[start..start + 1000], &bytes[..]);
    let peer_row = server.streams.find(0);
    assert_eq!(server.streams.recv_high[peer_row], 1000);
    assert!(server.application.ack_owed);
    assert_eq!(server.timers.deadline(ACK_TIMER), Some(Time(45)));
    // The same datagram again is a duplicate after authentication.
    let mut again = copy;
    assert!(matches!(
        server.receive(&mut again, Time(21)),
        Err(ReceiveError::Discard(Discard::Duplicate))
    ));
    assert_eq!(server.streams.recv_high[peer_row], 1000);
    assert_eq!(client.application.len, 1);
    assert_eq!(client.application.in_flight, copy_len(&client));
}

#[test]
fn empty_fin_and_fin_after_data_use_no_flow_control_credit() {
    for bytes in [b"".as_slice(), b"data".as_slice()] {
        let final_size = bytes.len() as u64;
        let (mut client, mut server) = pair_with_client(|c| c.max_data_peer = final_size);
        let row = client.streams.open_local(0).unwrap();
        client.streams.send_max[row] = final_size;
        if !bytes.is_empty() {
            let mut data = send(&mut client, row, bytes);
            assert!(server.receive(&mut data, Time(11)).is_ok());
            assert!(!server.streams.fin_known[server.streams.find(0)]);
        }
        let mut packet = [0; 128];
        let written = client.send_stream(&mut packet, row, b"", true, Time(12));
        let total = match written {
            Ok(total) => total,
            Err(_) => panic!("FIN consumes no credit"),
        };
        let fin_packet = client.application.slot(client.application.next - 1);
        assert_eq!(client.application.sent_offset[fin_packet], final_size);
        assert_eq!(client.application.sent_stream_bytes[fin_packet], 0);
        assert!(client.application.sent_fin[fin_packet]);
        let received = server.receive(&mut packet[..total], Time(13));
        assert!(matches!(received, Ok(r) if r.summary.stream_bytes == 0));
        let peer_row = server.streams.find(0);
        assert!(server.streams.fin_known[peer_row]);
        assert_eq!(server.streams.final_size[peer_row], final_size);
        assert_eq!(client.streams.data_sent, final_size);
        assert!(client.streams.send_fin_known[row]);

        client.streams.control.receive_max_data(final_size + 1);
        client.streams.raise_max_stream_data(row, final_size + 1);
        assert!(matches!(
            client.send_stream(&mut packet, row, b"x", false, Time(14)),
            Err(SendRefusal::Blocked)
        ));
        assert!(matches!(
            client.send_stream(&mut packet, row, b"", true, Time(14)),
            Err(SendRefusal::Blocked)
        ));
    }
}

#[test]
fn fin_carried_with_data_prevents_extension() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let mut packet = [0; 128];
    let total = match client.send_stream(&mut packet, row, b"x", true, Time(1)) {
        Ok(total) => total,
        Err(_) => panic!("data and FIN should fit"),
    };
    let first = client.application.slot(0);
    assert_eq!(client.application.sent_bytes[first], total as u64);
    assert_eq!(client.application.sent_stream_bytes[first], 1);
    assert!(client.application.sent_fin[first]);
    assert!(server.receive(&mut packet[..total], Time(2)).is_ok());
    let peer_row = server.streams.find(0);
    assert!(server.streams.fin_known[peer_row]);
    assert_eq!(server.streams.final_size[peer_row], 1);
    assert_eq!(client.streams.send_high[row], 1);
    assert!(matches!(
        client.send_stream(&mut packet, row, b"y", false, Time(3)),
        Err(SendRefusal::Blocked)
    ));
    assert_eq!(client.streams.send_high[row], 1);
}

#[test]
fn lost_empty_fin_is_repaired_once_and_acknowledged() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let other = client.streams.open_local(4).unwrap();
    let mut packet = [0; 128];
    assert!(
        client
            .send_stream(&mut packet, row, b"", true, Time(1))
            .is_ok()
    );
    for _ in 0..3 {
        send(&mut client, other, b"data");
    }
    let mut ack = protected_frames(&mut server, 0, &ack_frame(3, 2, &[]));
    assert!(client.receive(&mut ack, Time(20)).is_ok());
    assert!(client.streams.send_fin_pending[row]);
    assert!(!client.streams.send_fin_acknowledged[row]);
    let total = match client.send_stream(&mut packet, row, b"", false, Time(21)) {
        Ok(total) => total,
        Err(_) => panic!("lost FIN should be sent again"),
    };
    assert!(server.receive(&mut packet[..total], Time(22)).is_ok());
    let peer_row = server.streams.find(0);
    assert!(server.streams.fin_known[peer_row]);
    assert_eq!(server.streams.final_size[peer_row], 0);
    let mut ack = protected_frames(&mut server, 1, &ack_frame(4, 0, &[]));
    assert!(client.receive(&mut ack, Time(23)).is_ok());
    assert!(client.streams.send_fin_acknowledged[row]);
    assert!(!client.streams.send_fin_pending[row]);
    assert!(matches!(
        client.send_stream(&mut packet, row, b"", true, Time(24)),
        Err(SendRefusal::Blocked)
    ));
}

#[test]
fn later_eliciting_packets_keep_or_expedite_the_ack_deadline() {
    let (mut client, mut server) = pair();
    let mut first = protected_frames(&mut client, 0, &[1]);
    assert!(server.receive(&mut first, Time(20)).is_ok());
    assert_eq!(server.timers.deadline(ACK_TIMER), Some(Time(45)));
    let mut second = protected_frames(&mut client, 1, &[1]);
    assert!(server.receive(&mut second, Time(40)).is_ok());
    assert_eq!(server.timers.deadline(ACK_TIMER), Some(Time(40)));
    let mut third = protected_frames(&mut client, 2, &[1]);
    assert!(server.receive(&mut third, Time(50)).is_ok());
    assert_eq!(server.timers.deadline(ACK_TIMER), Some(Time(40)));
    assert_eq!(server.timers.deadline(IDLE_TIMER), Some(Time(30_050)));
}

#[test]
fn ack_only_receipt_and_first_subsequent_eliciting_send_restart_idle() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    send(&mut client, row, b"data");
    assert_eq!(client.timers.deadline(IDLE_TIMER), Some(Time(30_010)));

    let mut ack = protected_frames(&mut server, 0, &ack_frame(0, 0, &[]));
    assert!(client.receive(&mut ack, Time(20)).is_ok());
    assert_eq!(client.timers.deadline(ACK_TIMER), None);
    assert_eq!(client.timers.deadline(LOSS_TIMER), None);
    assert_eq!(client.timers.deadline(IDLE_TIMER), Some(Time(30_020)));
    let mut packet = [0; 128];
    assert!(
        client
            .send_stream(&mut packet, row, b"data", false, Time(30))
            .is_ok()
    );
    assert_eq!(client.timers.deadline(IDLE_TIMER), Some(Time(30_030)));
    assert!(
        client
            .send_stream(&mut packet, row, b"data", false, Time(40))
            .is_ok()
    );
    assert_eq!(client.timers.deadline(IDLE_TIMER), Some(Time(30_030)));
}

#[test]
fn congestion_experienced_acks_immediately_without_enabling_idle_timeout() {
    let (mut client, mut server) = pair();
    server.idle_timeout = 0;
    let mut ping = protected_frames(&mut client, 0, &[1]);
    assert!(server.receive_with_ecn(&mut ping, Time(7), true).is_ok());
    assert_eq!(server.timers.deadline(ACK_TIMER), Some(Time(7)));
    assert_eq!(server.timers.deadline(IDLE_TIMER), None);
}

fn copy_len(conn: &Conn) -> u64 {
    conn.application.sent_bytes[conn.application.head]
}

#[test]
fn a_changed_octet_fails_authentication_and_is_counted() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let mut packet = send(&mut client, row, &data(100));
    let last = packet.len() - 20;
    packet[last] ^= 1;
    assert!(matches!(
        server.receive(&mut packet, Time(20)),
        Err(ReceiveError::Discard(Discard::Authentication))
    ));
    assert_eq!(server.auth_failures, 1);
    assert_eq!(server.application.ranges, 0);
}

#[test]
fn authentication_failure_limit_is_independent_of_the_send_limit() {
    let (mut client, mut server) = pair();
    client.integrity_limit = 2;
    client.auth_failures = 1;
    let row = client.streams.open_local(0).unwrap();
    let mut bad = protected_frames(&mut server, 0, &[1; 32]);
    *bad.last_mut().unwrap() ^= 1;
    let mut last_allowed = bad.clone();
    assert!(matches!(
        client.receive(&mut last_allowed, Time(20)),
        Err(ReceiveError::Discard(Discard::Authentication))
    ));
    assert_eq!(client.auth_failures, 2);
    assert!(matches!(client.phase, State::Confirmed));
    assert!(matches!(
        client.receive(&mut bad, Time(21)),
        Err(ReceiveError::Close(Error::AeadLimitReached))
    ));
    assert_eq!(client.auth_failures, 3);
    assert!(matches!(client.phase, State::Closing));
    assert!(matches!(client.close_error, Some(Error::AeadLimitReached)));
    let mut valid = protected_frames(&mut server, 1, &[1]);
    assert!(matches!(
        client.receive(&mut valid, Time(22)),
        Err(ReceiveError::Discard(Discard::Closed))
    ));
    assert!(matches!(
        client.send_stream(&mut [0; 128], row, b"data", false, Time(23)),
        Err(SendRefusal::Closed)
    ));
    assert_eq!(client.application.ranges, 0);
}

#[test]
fn frame_error_rolls_back_the_packet_and_enters_closing() {
    let mut incomplete_ecn = ack_frame(0, 0, &[]);
    incomplete_ecn[0] = 0x03;
    incomplete_ecn.extend_from_slice(&[0, 0]);

    // Largest names an unsent packet, but the additional range falls below zero.
    let unsent_with_negative_range = ack_frame(2, 0, &[(1, 0)]);

    let mut later_error = ack_frame(0, 0, &[]);
    // Valid MAX_DATA and STREAM, followed by a MAX_DATA missing its value.
    later_error.extend_from_slice(&[0x10, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]);
    later_error.extend_from_slice(&[0x0a, 1, 1, b'x', 0x10]);
    for frames in [incomplete_ecn, unsent_with_negative_range, later_error] {
        let (mut client, mut server) = pair();
        let row = client.streams.open_local(0).unwrap();
        let sent_bytes = send(&mut client, row, b"data").len() as u64;
        let mut bad = protected_frames(&mut server, 0, &frames);
        assert!(matches!(
            client.receive(&mut bad, Time(20)),
            Err(ReceiveError::Close(Error::FrameEncoding))
        ));
        assert!(matches!(client.phase, State::Closing));
        assert!(matches!(client.close_error, Some(Error::FrameEncoding)));
        assert_eq!(client.application.base, 0);
        assert_eq!(client.application.len, 1);
        assert_eq!(client.application.in_flight, sent_bytes);
        assert!(client.application.sent_outstanding[0]);
        assert!(!client.application.acked_any);
        assert_eq!(client.application.ranges, 0);
        assert_eq!(client.streams.control.peer_max_data(), 1 << 20);
        assert_eq!(client.streams.find(1), STREAMS);
        assert!(matches!(
            client.send_stream(&mut [0; 128], row, b"data", false, Time(21)),
            Err(SendRefusal::Closed)
        ));
    }
}

#[test]
fn ack_ecn_consumes_exactly_three_counts_before_ping() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    send(&mut client, row, b"data");

    let mut frames = ack_frame(0, 0, &[]);
    frames[0] = 0x03;
    // ECT(0) and ECT(1) use a longer legal encoding. The final 0x01 is PING.
    frames.extend_from_slice(&[0x40, 0x01, 0x80, 0x00, 0x00, 0x02, 0x03, 0x01]);
    let mut wire = protected_frames(&mut server, 0, &frames);
    let Ok(received) = client.receive(&mut wire, Time(20)) else {
        panic!("valid ACK_ECN followed by PING was refused");
    };

    assert_eq!(received.summary.acked, 1);
    assert_eq!(received.summary.ranges, 1);
    assert!(received.summary.eliciting);
    assert_eq!(client.application.in_flight, 0);
    assert_eq!(client.application.len, 0);
}

#[test]
fn packet_numbers_survive_truncation_in_order() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    for n in 0..600u64 {
        let mut packet = send(&mut client, row, &data(10));
        let received = match server.receive(&mut packet, Time(20)) {
            Ok(r) => r,
            Err(_) => panic!("receive {n}"),
        };
        assert_eq!(received.number, n);
        if n % 100 == 99 {
            // Acknowledge everything so the ring and the encoding stay short.
            let frame = ack_frame(n, n - client.application.base, &[]);
            let mut summary = Summary::new();
            let end = client.application.read_ack(
                &mut client.streams,
                &frame,
                1,
                false,
                30,
                1,
                &mut summary,
            );
            assert!(matches!(end, Ok(e) if e == frame.len()));
        }
    }
    assert_eq!(server.application.ranges, 1);
    assert_eq!(server.application.range_low[0], 0);
    assert_eq!(server.application.range_high[0], 599);
}

#[test]
fn reordered_packets_decode_and_merge_ranges() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let mut packets: Vec<Vec<u8>> = (0..8).map(|_| send(&mut client, row, &data(5))).collect();
    for i in [3usize, 0, 7, 1, 2, 6, 4, 5] {
        let received = match server.receive(&mut packets[i], Time(20)) {
            Ok(r) => r,
            Err(_) => panic!("receive {i}"),
        };
        assert_eq!(received.number, i as u64);
    }
    assert_eq!(server.application.ranges, 1);
    assert_eq!(server.application.range_high[0], 7);
}

#[test]
fn an_ack_marks_ranges_and_remembers_declared_losses() {
    let (mut client, _) = pair();
    let row = client.streams.open_local(0).unwrap();
    for _ in 0..10 {
        send(&mut client, row, &data(100));
    }
    assert_eq!(client.streams.send_next[row], 1000);
    // Acknowledges 7..=9 and 3..=4.
    let frame = ack_frame(9, 2, &[(1, 1)]);
    let mut summary = Summary::new();
    let end = client.application.read_ack(
        &mut client.streams,
        &frame,
        1,
        false,
        10,
        1000,
        &mut summary,
    );
    assert!(matches!(end, Ok(e) if e == frame.len()));
    assert_eq!(summary.acked, 5);
    assert_eq!(summary.ranges, 2);
    // 0, 1, 2, 5 and 6 are three or more below 9.
    assert_eq!(summary.lost, 5);
    assert_eq!(client.application.len, 10);
    assert_eq!(client.application.base, 0);
    assert!(client.application.sent_acknowledged[client.application.slot(9)]);
    assert!(!client.application.sent_acknowledged[client.application.slot(0)]);
    assert_eq!(client.application.in_flight, 0);
    // Recovery reports old ranges without moving the fresh send position.
    assert_eq!(client.streams.send_next[row], 1000);
    assert_eq!(client.streams.send_high[row], 1000);
}

#[test]
fn malformed_acks_are_refused() {
    let (mut client, _) = pair();
    let row = client.streams.open_local(0).unwrap();
    for _ in 0..4 {
        send(&mut client, row, &data(10));
    }
    let mut summary = Summary::new();
    let unsent = ack_frame(4, 0, &[]);
    assert!(matches!(
        client
            .application
            .read_ack(&mut client.streams, &unsent, 1, false, 10, 1, &mut summary),
        Err(Error::ProtocolViolation)
    ));
    let underflow = ack_frame(3, 1, &[(5, 0)]);
    assert!(matches!(
        client.application.read_ack(
            &mut client.streams,
            &underflow,
            1,
            false,
            10,
            1,
            &mut summary
        ),
        Err(Error::FrameEncoding)
    ));
    assert!(
        client.application.sent_outstanding[..4]
            .iter()
            .all(|held| *held)
    );
    assert_eq!(summary.acked, 0);
    let first_too_long = ack_frame(3, 4, &[]);
    assert!(matches!(
        client.application.read_ack(
            &mut client.streams,
            &first_too_long,
            1,
            false,
            10,
            1,
            &mut summary
        ),
        Err(Error::FrameEncoding)
    ));
    // A range count far beyond the octets present ends at the frame's end.
    let mut huge = ack_frame(3, 0, &[]);
    let count_at = 3;
    huge[count_at] = 0xc0 | 0x3f;
    huge.truncate(count_at + 1);
    huge.extend_from_slice(&[0xff; 7]);
    huge.push(0);
    assert!(matches!(
        client
            .application
            .read_ack(&mut client.streams, &huge, 1, false, 10, 1, &mut summary),
        Err(Error::FrameEncoding)
    ));
}

#[test]
fn ack_work_is_bounded_by_tracked_packets_and_ranges() {
    let (mut client, _) = pair();
    let row = client.streams.open_local(0).unwrap();
    for _ in 0..SENT_SLOTS {
        send(&mut client, row, &data(1));
    }
    let mut packet = vec![0u8; 1452];
    assert!(matches!(
        client.send_stream(&mut packet, row, &data(1), false, Time(10)),
        Err(SendRefusal::Tracking)
    ));
    // Every other packet, as many ranges as fit.
    let top = SENT_SLOTS as u64 - 1;
    let ranges: Vec<(u64, u64)> = (0..63).map(|_| (0, 0)).collect();
    let frame = ack_frame(top, 0, &ranges);
    let mut summary = Summary::new();
    let end = client.application.read_ack(
        &mut client.streams,
        &frame,
        1,
        false,
        10,
        1000,
        &mut summary,
    );
    assert!(matches!(end, Ok(e) if e == frame.len()));
    assert_eq!(summary.acked, 64);
    assert_eq!(summary.ranges, 64);
    assert!(summary.visited <= 2 * SENT_SLOTS as u64);
}

#[test]
fn received_ranges_stay_bounded_and_forgotten_numbers_stay_duplicates() {
    let mut space = PacketSpace::new();
    let mut seen = Vec::new();
    // Every other number: each one is its own range.
    for i in 0..(3 * ACK_RANGES as u64) {
        let n = 2 * i;
        assert!(!space.is_duplicate(n));
        space.record_received(n);
        seen.push(n);
        assert!(space.ranges <= ACK_RANGES);
    }
    assert_eq!(space.ranges, ACK_RANGES);
    for n in 0..(6 * ACK_RANGES as u64) {
        let expected = n < space.receive_floor || seen.contains(&n);
        assert_eq!(space.is_duplicate(n), expected, "{n}");
    }
    // Filling the gaps merges ranges.
    for i in 0..(3 * ACK_RANGES as u64) {
        let n = 2 * i + 1;
        if !space.is_duplicate(n) {
            space.record_received(n);
        }
    }
    assert_eq!(space.ranges, 1);
}

#[test]
fn stream_limits_and_flow_control_are_refused() {
    let (_, mut server) = pair();
    // Client bidirectional streams 0, 4, 8, 12 are allowed; 16 is the fifth.
    assert!(matches!(
        server.streams.row_for_receive(16),
        Err(Error::StreamLimit)
    ));
    // A server-initiated stream the server never opened.
    assert!(matches!(
        server.streams.row_for_receive(1),
        Err(Error::StreamState)
    ));
    let row = match server.streams.row_for_receive(4) {
        Ok(r) => r,
        Err(_) => panic!("open"),
    };
    assert!(matches!(
        server.streams.receive_at(row, (1 << 16) - 10, 11, false),
        Err(Error::FlowControl)
    ));
    assert!(matches!(
        server.streams.receive_at(row, 0, 100, true),
        Ok(100)
    ));
    assert!(matches!(
        server.streams.receive_at(row, 50, 10, false),
        Ok(0)
    ));
    assert!(matches!(
        server.streams.receive_at(row, 100, 1, false),
        Err(Error::FinalSize)
    ));
    assert!(matches!(
        server.streams.receive_at(row, 0, 99, true),
        Err(Error::FinalSize)
    ));
    assert_eq!(server.streams.data_received, 100);
}

#[test]
fn connection_flow_control_spans_streams() {
    let mut cfg = config(Role::Server, 2, 1);
    cfg.max_data_local = 150;
    let mut server = Conn::new(
        &cfg,
        Mask { key: [3; 16] },
        [7; NONCE],
        Mask { key: [5; 16] },
        [9; NONCE],
    )
    .unwrap();
    let a = match server.streams.row_for_receive(0) {
        Ok(r) => r,
        Err(_) => panic!(),
    };
    let b = match server.streams.row_for_receive(4) {
        Ok(r) => r,
        Err(_) => panic!(),
    };
    assert!(matches!(
        server.streams.receive_at(a, 0, 100, false),
        Ok(100)
    ));
    assert!(matches!(
        server.streams.receive_at(b, 0, 51, false),
        Err(Error::FlowControl)
    ));
    assert!(matches!(server.streams.receive_at(b, 0, 50, false), Ok(50)));
}

#[test]
fn connection_ids_are_bounded_by_the_advertised_limit() {
    let mut ids = PeerIds::new(4);
    let token = [0u8; RESET_TOKEN];
    for seq in 1..=4u64 {
        assert!(ids.add(seq, 0, &[seq as u8; 8], &token).is_ok());
    }
    assert!(matches!(
        ids.add(5, 0, &[5; 8], &token),
        Err(Error::ConnectionIdLimit)
    ));
    // Retire Prior To 3 retires 1 and 2 and makes room.
    assert!(ids.add(5, 3, &[5; 8], &token).is_ok());
    assert_eq!(ids.active(), 3);
    assert_eq!(ids.retiring, 2);
    // A sequence already below Retire Prior To is retired at once.
    assert!(ids.add(2, 0, &[2; 8], &token).is_ok());
    assert_eq!(ids.retiring, 2);
    assert_eq!(ids.active(), 3);
    // The owed retirements are bounded too.
    for seq in 6..=9 {
        assert!(ids.add(seq, seq, &[seq as u8; 8], &token).is_ok());
    }
    assert_eq!(ids.retiring, 2 * ids.limit);
    assert!(matches!(
        ids.add(10, 10, &[10; 8], &token),
        Err(Error::ConnectionIdLimit)
    ));
}

fn new_cid_frame(seq: u8, prior: u8, id: u8) -> [u8; 28] {
    let mut frame = [id; 28];
    frame[..4].copy_from_slice(&[0x18, seq, prior, 8]);
    frame
}

#[test]
fn handshake_connection_id_counts_and_retirement_changes_the_wire_destination() {
    let (mut client, mut server) = pair();
    client.peer_ids.limit = 2;
    assert_eq!(client.peer_ids.active(), 1);
    let mut first = protected_frames(&mut server, 0, &new_cid_frame(1, 0, 3));
    assert!(client.receive(&mut first, Time(20)).is_ok());
    assert_eq!(client.peer_ids.active(), 2);
    let mut excess = protected_frames(&mut server, 1, &new_cid_frame(2, 0, 4));
    assert!(matches!(
        client.receive(&mut excess, Time(21)),
        Err(ReceiveError::Close(Error::ConnectionIdLimit))
    ));
    assert_eq!(client.peer_ids.active(), 2);

    let (mut client, mut server) = pair();
    client.peer_ids.limit = 2;
    let mut first = protected_frames(&mut server, 0, &new_cid_frame(1, 0, 3));
    assert!(client.receive(&mut first, Time(20)).is_ok());
    let mut retire_zero = protected_frames(&mut server, 1, &new_cid_frame(1, 1, 3));
    assert!(client.receive(&mut retire_zero, Time(21)).is_ok());
    assert_eq!(client.peer_ids.active(), 1);
    assert_eq!(client.peer_ids.retiring, 1);
    assert_eq!(client.peer_ids.retire_queue[0], 0);
    assert_eq!(client.peer_ids.sequence[client.peer_ids.selected], 1);
    let row = client.streams.open_local(0).unwrap();
    let emitted = send(&mut client, row, b"data");
    assert_eq!(&emitted[1..9], &[3; 8]);
}

#[test]
fn flow_control_limits_what_is_sent() {
    let mut cfg = config(Role::Client, 1, 2);
    cfg.max_stream_data_peer = 300;
    let mut client = Conn::new(
        &cfg,
        Mask { key: [5; 16] },
        [9; NONCE],
        Mask { key: [3; 16] },
        [7; NONCE],
    )
    .unwrap();
    let row = client.streams.open_local(0).unwrap();
    let mut packet = vec![0u8; 1452];
    let total = match client.send_stream(&mut packet, row, &data(1000), false, Time(1)) {
        Ok(t) => t,
        Err(_) => panic!(),
    };
    assert!(total < 400);
    assert_eq!(client.streams.send_next[row], 300);
    assert!(matches!(
        client.send_stream(&mut packet, row, &data(10), false, Time(1)),
        Err(SendRefusal::Blocked)
    ));
}

#[test]
fn spent_keys_refuse_to_send() {
    let mut cfg = config(Role::Client, 1, 2);
    cfg.key_limit = 2;
    let mut client = Conn::new(
        &cfg,
        Mask { key: [5; 16] },
        [9; NONCE],
        Mask { key: [3; 16] },
        [7; NONCE],
    )
    .unwrap();
    let row = client.streams.open_local(0).unwrap();
    let mut packet = vec![0u8; 1452];
    assert!(
        client
            .send_stream(&mut packet, row, &data(5), false, Time(1))
            .is_ok()
    );
    assert!(
        client
            .send_stream(&mut packet, row, &data(5), false, Time(1))
            .is_ok()
    );
    packet.fill(0xab);
    let flight = client.application.in_flight;
    assert!(matches!(
        client.send_stream(&mut packet, row, &data(5), false, Time(1)),
        Err(SendRefusal::KeysSpent)
    ));
    assert!(packet.iter().all(|&byte| byte == 0xab));
    assert_eq!(client.application.len, 2);
    assert_eq!(client.application.in_flight, flight);
    assert_eq!(client.streams.send_next[row], 10);
    assert_eq!(client.application_write.as_ref().unwrap().packets, 2);

    client.application_write = None;
    assert!(matches!(
        client.send_stream(&mut packet, row, &data(5), false, Time(1)),
        Err(SendRefusal::NoKeys)
    ));
    assert!(packet.iter().all(|&byte| byte == 0xab));
    assert_eq!(client.application.len, 2);
    assert_eq!(client.application.in_flight, flight);
    assert_eq!(client.streams.send_next[row], 10);
}

#[test]
fn chosen_packet_number_lengths_are_minimal_and_sufficient() {
    for (acked, largest, number) in [
        (false, 0u64, 0u64),
        (false, 0, 255),
        (false, 0, 256),
        (true, 0xabe8b3, 0xac5c02),
        (true, 0xabe8b3, 0xace8fe),
        (true, 10, 11),
    ] {
        let octets = packet_number_octets(acked, largest, number);
        assert!((1..=4).contains(&octets));
        let window = 1u64 << (8 * octets);
        let enough = |w: u64| {
            if acked {
                2 * (number - largest) < w
            } else {
                number < w
            }
        };
        assert!(enough(window));
        if octets > 1 {
            assert!(!enough(1u64 << (8 * (octets - 1))));
        }
    }
    assert_eq!(packet_number_octets(false, 0, 1 << 32), 0);
}

#[test]
fn ack_frames_update_the_estimates_in_order_with_their_ack_delay() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let _ = send_at(&mut client, row, &[1], Time(10));
    let _ = send_at(&mut client, row, &[2], Time(20));
    // One packet with two ACK frames, each newly acknowledging its largest.
    // The second carries ACK Delay 10,000, which the peer's exponent 3
    // scales to 80,000 microseconds, 80 ms (RFC 9000 section 19.3).
    let mut frames = ack_frame(0, 0, &[]);
    let mut second = vec![0u8; 16];
    second[0] = 0x02;
    let mut at = write_varint(&mut second, 1, 1);
    at = write_varint(&mut second, at, 10_000);
    at = write_varint(&mut second, at, 0);
    at = write_varint(&mut second, at, 0);
    second.truncate(at);
    frames.extend(second);
    let mut packet = protected_frames(&mut server, 0, &frames);
    let receipt = client.receive(&mut packet, Time(100)).ok().unwrap();
    assert_eq!(receipt.summary.acked, 2);
    // RFC 9002 section 5.3. The first frame's sample, 90, initializes the
    // estimates. The second's, 80, lowers min_rtt to 80; on a confirmed
    // connection its delay is capped at max_ack_delay 25, and 80 + 25 > 80,
    // so the sample is used unadjusted: smoothed (7 * 90 + 80) / 8 = 88,
    // rttvar (3 * 45 + 10) / 4 = 36.
    assert_eq!(client.recovery.rtt.latest_rtt(), Some(80));
    assert_eq!(client.recovery.rtt.minimum_rtt(), Some(80));
    assert_eq!(client.recovery.rtt.smoothed_rtt(), 88);
    assert_eq!(client.recovery.rtt.rtt_variation(), 36);
}

/// A cipher whose seal fails from the given send on (counting from zero).
struct FailFrom {
    mask: Mask,
    from: u32,
    sealed: core::cell::Cell<u32>,
}

impl Aead for FailFrom {
    fn seal(&self, nonce: &[u8; NONCE], packet: &mut [u8], header: usize, payload: usize) -> bool {
        let count = self.sealed.get();
        self.sealed.set(count + 1);
        if count >= self.from {
            return false;
        }
        self.mask.seal(nonce, packet, header, payload)
    }
    fn open(&self, nonce: &[u8; NONCE], packet: &mut [u8], header: usize, payload: usize) -> bool {
        self.mask.open(nonce, packet, header, payload)
    }
    fn mask(&self, sample: &[u8; SAMPLE]) -> [u8; MASK] {
        self.mask.mask(sample)
    }
}

fn failing_client(from: u32) -> Connection<FailFrom> {
    let cipher = |key| FailFrom {
        mask: Mask { key },
        from,
        sealed: core::cell::Cell::new(0),
    };
    Connection::new(
        &config(Role::Client, 1, 2),
        cipher([5; 16]),
        [9; NONCE],
        cipher([3; 16]),
        [7; NONCE],
    )
    .unwrap()
}

/// The connection spec's `Step.sealFailure`: a failed seal spends its
/// packet number, records nothing as sent, and closes the connection with
/// INTERNAL_ERROR once (RFC 9000 sections 10.2 and 12.3, RFC 9001 section 5.3).
#[test]
fn failed_seal_spends_its_number_and_closes_with_internal_error() {
    let mut client = failing_client(1);
    let row = client.streams.open_local(0).unwrap();
    let mut packet = vec![0u8; 1452];
    assert!(
        client
            .send_stream(&mut packet, row, b"first", false, Time(10))
            .is_ok()
    );
    assert_eq!(client.application.next, 1);
    assert_eq!(client.application.len, 1);
    let flight = client.application.in_flight;
    let sealed = client.application_write.as_ref().unwrap().packets;

    let refused = client.send_stream(&mut packet, row, b"second", false, Time(11));
    assert!(matches!(refused, Err(SendRefusal::SealFailed)));
    assert_eq!(client.application.next, 2);
    assert_eq!(client.application.len, 1);
    assert_eq!(client.application.in_flight, flight);
    assert_eq!(client.application_write.as_ref().unwrap().packets, sealed);
    assert_eq!(client.streams.send_next[row], 5);
    assert!(matches!(client.phase, State::Closing));
    assert!(matches!(client.close_error, Some(Error::Internal)));

    // Once: the closing connection sends nothing more and keeps its error.
    let again = client.send_stream(&mut packet, row, b"third", false, Time(12));
    assert!(matches!(again, Err(SendRefusal::Closed)));
    assert_eq!(client.application.next, 2);
    assert!(matches!(client.close_error, Some(Error::Internal)));
}

fn client_with_delays(local: u64, peer: u64) -> Conn {
    let mut settings = config(Role::Client, 1, 2);
    settings.local_max_ack_delay = local;
    settings.peer_max_ack_delay = peer;
    Conn::new(
        &settings,
        Mask { key: [5; 16] },
        [9; NONCE],
        Mask { key: [3; 16] },
        [7; NONCE],
    )
    .unwrap()
}

/// RFC 9000 section 13.2.1: this endpoint delays its ACK by at most its own
/// max_ack_delay; RFC 9002 section 6.2.1: the PTO adds the peer's.
#[test]
fn local_and_peer_max_ack_delay_are_used_apart() {
    let (_, mut server) = pair();
    let near = client_with_delays(10, 25);
    let far = client_with_delays(10, 100);
    assert_eq!(far.pto(), near.pto() + 75);
    assert_eq!(client_with_delays(40, 25).pto(), near.pto());

    let mut client = client_with_delays(10, 25);
    let row = server.streams.open_local(1).unwrap();
    let mut packet = send_at(&mut server, row, b"data", Time(20));
    assert!(client.receive(&mut packet, Time(30)).is_ok());
    assert_eq!(client.timers.deadline(ACK_TIMER), Some(Time(40)));
}

/// RFC 9001 Appendix A.2: the client Initial IV with packet number 2.
#[test]
fn nonce_matches_rfc9001_appendix_a() {
    let iv = [
        0xfa, 0x04, 0x4b, 0x2f, 0x42, 0xa3, 0xfd, 0x3b, 0x46, 0xfb, 0x25, 0x5c,
    ];
    let expected = [
        0xfa, 0x04, 0x4b, 0x2f, 0x42, 0xa3, 0xfd, 0x3b, 0x46, 0xfb, 0x25, 0x5e,
    ];
    assert_eq!(nonce(&iv, 2), expected);
}
