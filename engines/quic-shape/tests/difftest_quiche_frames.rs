mod support;

use fictionet_core::Time;
use fictionet_crypto::{Aead as CryptoAead, ChaCha20Poly1305, Sha256, quic};
use fictionet_engine_quic_shape::*;
use support::*;

fn accept(receiver: &mut Conn, sender: &mut Conn, number: u8, bytes: &[u8]) -> Received {
    let mut packet = protected_frames(sender, number, bytes);
    match receiver.receive(&mut packet, Time(100)) {
        Ok(received) => received,
        Err(ReceiveError::Close(Error::Unsupported)) => {
            panic!("valid frame rejected as unsupported")
        }
        Err(_) => panic!("valid protected frame rejected"),
    }
}

fn new_id(sequence: u64, prior: u64, value: u8) -> Vec<u8> {
    let mut bytes = frame(0x18, &[sequence, prior]);
    bytes.push(8);
    bytes.extend_from_slice(&[value; 8]);
    bytes.extend_from_slice(&[value.wrapping_add(1); RESET_TOKEN]);
    bytes
}

/// Ports quiche frame.rs padding and RFC 9000 sections 19.1 and 13.2.1.
#[test]
fn qframe_padding() {
    let (mut client, mut server) = pair();
    let received = accept(&mut server, &mut client, 0, &[0; 128]);
    assert!(!received.summary.eliciting);
    assert!(!server.application.ack_owed);
    assert!(server.application.is_duplicate(0));
}

/// Ports quiche frame.rs ping and RFC 9000 sections 19.2 and 13.2.1.
#[test]
fn qframe_ping() {
    let (mut client, mut server) = pair();
    let received = accept(&mut server, &mut client, 0, &[1]);
    assert!(received.summary.eliciting);
    assert!(server.application.ack_owed);
    assert!(server.application.is_duplicate(0));
}

fn receive_ack_ranges(ecn: bool) {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    for _ in 0..20 {
        send_at(&mut client, row, &[7], Time(10));
    }
    let mut bytes = ack_frame(18, 3, &[(2, 2), (1, 2)]);
    if ecn {
        bytes[0] = 3;
        bytes.extend_from_slice(&frame(100, &[200, 300]));
    }
    let received = accept(&mut client, &mut server, 0, &bytes);
    assert!(!received.summary.eliciting);
    for number in 0..20 {
        let expected =
            (4..=6).contains(&number) || (9..=11).contains(&number) || (15..=18).contains(&number);
        assert_eq!(client.application.sent_acknowledged[number], expected);
    }
    assert!(client.application.sent_outstanding[19]);
}

/// Ports quiche frame.rs ack and RFC 9000 sections 19.3 and 19.3.1.
#[test]
fn qframe_ack() {
    receive_ack_ranges(false);
}

/// Ports quiche frame.rs ack_ecn and RFC 9000 sections 19.3 and 19.3.2.
#[test]
fn qframe_ack_ecn() {
    receive_ack_ranges(true);
}

/// Ports quiche frame.rs stream and RFC 9000 sections 19.8 and 4.5.
#[test]
fn qframe_stream() {
    let (mut client, _) = pair();
    let mut cfg = config(Role::Server, 2, 1);
    cfg.peer_bidi_limit = 12;
    cfg.max_data_local = 2_000_000;
    cfg.max_stream_data_local = 2_000_000;
    let mut server = connection(&cfg);
    let offset = 1_230_976;
    let data = b"stream bytes";
    accept(
        &mut server,
        &mut client,
        0,
        &stream_frame(32, offset, data, true),
    );
    let row = server.streams.find(32);
    assert!(row < STREAMS);
    assert_eq!(server.streams.recv_high[row], offset + data.len() as u64);
    assert!(server.streams.fin_known[row]);
    assert_eq!(server.streams.final_size[row], offset + data.len() as u64);
    assert_eq!(server.streams.data_received, offset + data.len() as u64);
}

/// Ports quiche frame.rs stream_too_big and RFC 9000 section 19.8.
#[test]
fn qframe_stream_too_big() {
    let (mut client, mut server) = pair();
    let bytes = stream_frame(0, PN_LIMIT - 11, &[1; 12], true);
    let mut packet = protected_frames(&mut client, 0, &bytes);
    assert!(matches!(
        server.receive(&mut packet, Time(100)),
        Err(ReceiveError::Close(
            Error::FrameEncoding | Error::FlowControl
        ))
    ));
    assert!(matches!(
        server.close_error,
        Some(Error::FrameEncoding | Error::FlowControl)
    ));
}

/// Ports quiche frame.rs max_data and RFC 9000 section 19.9.
#[test]
fn qframe_max_data() {
    let (mut client, mut server) = pair();
    accept(&mut client, &mut server, 0, &frame(0x10, &[128_318_273]));
    assert_eq!(client.streams.max_data_peer, 128_318_273);
    accept(&mut client, &mut server, 1, &frame(0x10, &[42]));
    assert_eq!(client.streams.max_data_peer, 128_318_273);
}

/// Ports quiche frame.rs max_stream_data and RFC 9000 section 19.10.
#[test]
fn qframe_max_stream_data() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    accept(&mut client, &mut server, 0, &frame(0x11, &[0, 128_318_273]));
    assert_eq!(client.streams.send_max[row], 128_318_273);
    accept(&mut client, &mut server, 1, &frame(0x11, &[0, 42]));
    assert_eq!(client.streams.send_max[row], 128_318_273);
}

/// Ports quiche frame.rs new_connection_id and RFC 9000 section 19.15.
#[test]
fn qframe_new_connection_id() {
    let (mut client, mut server) = pair();
    accept(&mut client, &mut server, 0, &new_id(123_213, 122_211, 17));
    let selected = client.peer_ids.selected;
    assert!(client.peer_ids.used[selected]);
    assert_eq!(client.peer_ids.sequence[selected], 123_213);
    assert_eq!(client.peer_ids.retire_prior_to, 122_211);
    assert_eq!(&client.peer_ids.id[selected][..8], &[17; 8]);
    assert_eq!(client.peer_ids.token[selected], [18; RESET_TOKEN]);
    assert!(client.peer_ids.retire_queue[..client.peer_ids.retiring].contains(&0));
}

/// Ports quiche frame.rs reset_stream and RFC 9000 sections 19.4 and 4.5.
/// Also checks the receive property of tests.rs reset_stream_data_recvd
/// and reset_stream_data_not_recvd; application read notifications need an API.
#[test]
#[ignore = "difftest finding PENDING: valid RESET_STREAM is rejected as unsupported"]
fn qframe_reset_stream() {
    let (mut client, mut server) = pair();
    accept(&mut server, &mut client, 0, &frame(4, &[0, 21_123_767, 25]));
    let row = server.streams.find(0);
    assert!(row < STREAMS);
    assert!(server.streams.fin_known[row]);
    assert_eq!(server.streams.final_size[row], 25);
    assert_eq!(server.streams.data_received, 25);
}

/// Ports quiche frame.rs stop_sending and RFC 9000 section 19.5.
/// Also checks the receive property of tests.rs stop_sending and stop_sending_fin;
/// reset output and buffered FIN scheduling need an API.
#[test]
#[ignore = "difftest finding PENDING: valid STOP_SENDING is rejected as unsupported"]
fn qframe_stop_sending() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let mut stream = send_at(&mut client, row, b"active stream", Time(10));
    assert!(server.receive(&mut stream, Time(11)).is_ok());
    accept(&mut client, &mut server, 0, &frame(5, &[0, 15_352]));
    assert!(matches!(client.phase, State::Confirmed));
}

/// Ports quiche frame.rs max_streams_bidi and RFC 9000 section 19.11.
#[test]
#[ignore = "difftest finding PENDING: valid MAX_STREAMS is rejected as unsupported"]
fn qframe_max_streams_bidi() {
    let (mut client, mut server) = pair();
    accept(&mut client, &mut server, 0, &frame(0x12, &[128_318_273]));
    assert!(matches!(client.phase, State::Confirmed));
}

/// Ports quiche frame.rs max_streams_uni and RFC 9000 section 19.11.
#[test]
#[ignore = "difftest finding PENDING: valid MAX_STREAMS is rejected as unsupported"]
fn qframe_max_streams_uni() {
    let (mut client, mut server) = pair();
    accept(&mut client, &mut server, 0, &frame(0x13, &[128_318_273]));
    assert!(matches!(client.phase, State::Confirmed));
}

/// Ports quiche frame.rs data_blocked and RFC 9000 section 19.12.
#[test]
#[ignore = "difftest finding PENDING: valid DATA_BLOCKED is rejected as unsupported"]
fn qframe_data_blocked() {
    let (mut client, mut server) = pair();
    let maximum = server.streams.max_data_local;
    accept(&mut server, &mut client, 0, &frame(0x14, &[maximum]));
    assert!(server.streams.max_data_local >= maximum);
    assert_eq!(server.streams.data_received, 0);
}

/// Ports quiche frame.rs stream_data_blocked and RFC 9000 section 19.13.
#[test]
#[ignore = "difftest finding PENDING: valid STREAM_DATA_BLOCKED is rejected as unsupported"]
fn qframe_stream_data_blocked() {
    let (mut client, mut server) = pair();
    let limit = server.streams.initial_recv_max;
    accept(&mut server, &mut client, 0, &frame(0x15, &[0, limit]));
    let row = server.streams.find(0);
    assert!(row < STREAMS);
    assert!(server.streams.recv_max[row] >= limit);
}

/// Ports quiche frame.rs streams_blocked_bidi and RFC 9000 section 19.14.
#[test]
#[ignore = "difftest finding PENDING: valid STREAMS_BLOCKED is rejected as unsupported"]
fn qframe_streams_blocked_bidi() {
    let (mut client, mut server) = pair();
    let limit = server.streams.peer_bidi_limit;
    accept(&mut server, &mut client, 0, &frame(0x16, &[limit]));
    assert!(server.streams.peer_bidi_limit >= limit);
}

/// Ports quiche frame.rs streams_blocked_uni and RFC 9000 section 19.14.
#[test]
#[ignore = "difftest finding PENDING: valid STREAMS_BLOCKED is rejected as unsupported"]
fn qframe_streams_blocked_uni() {
    let (mut client, mut server) = pair();
    let limit = server.streams.peer_uni_limit;
    accept(&mut server, &mut client, 0, &frame(0x17, &[limit]));
    assert!(server.streams.peer_uni_limit >= limit);
}

/// Ports quiche frame.rs connection_close and RFC 9000 sections 19.19 and 10.2.2.
/// Also checks the close transition in tests.rs peer_error; its getter needs an API.
#[test]
#[ignore = "difftest finding PENDING: peer CONNECTION_CLOSE does not enter draining"]
fn qframe_connection_close() {
    let (mut client, mut server) = pair();
    let mut packet = protected_frames(&mut server, 0, &frame(0x1c, &[0xbeef, 523_423, 0]));
    let _ = client.receive(&mut packet, Time(100));
    assert!(matches!(client.phase, State::Draining | State::Closed));
}

/// Ports quiche frame.rs application_close and RFC 9000 sections 19.19 and 10.2.2.
/// Also checks tests.rs app_peer_error; application error reporting needs an API.
#[test]
#[ignore = "difftest finding PENDING: peer application CONNECTION_CLOSE does not enter draining"]
fn qframe_application_close() {
    let (mut client, mut server) = pair();
    let mut packet = protected_frames(&mut server, 0, &frame(0x1d, &[0xbeef, 0]));
    let _ = client.receive(&mut packet, Time(100));
    assert!(matches!(client.phase, State::Draining | State::Closed));
}

/// Ports quiche frame.rs handshake_done and RFC 9000 section 19.20.
#[test]
#[ignore = "difftest finding PENDING: client rejects a retransmitted HANDSHAKE_DONE"]
fn qframe_handshake_done() {
    let (mut client, mut server) = pair();
    accept(&mut client, &mut server, 0, &[0x1e]);
    assert!(matches!(client.phase, State::Confirmed));
}

/// Ports quiche frame.rs new_token and RFC 9000 section 19.7.
#[test]
#[ignore = "difftest finding PENDING: client rejects a valid NEW_TOKEN"]
fn qframe_new_token() {
    let (mut client, mut server) = pair();
    let token = b"a future connection token";
    let mut bytes = frame(7, &[token.len() as u64]);
    bytes.extend_from_slice(token);
    accept(&mut client, &mut server, 0, &bytes);
    assert!(matches!(client.phase, State::Confirmed));
}

/// Ports quiche frame.rs retire_connection_id and RFC 9000 section 19.16.
#[test]
#[ignore = "difftest finding PENDING: retiring an unissued CID has the wrong transport error"]
fn qframe_retire_connection_id() {
    let (mut client, mut server) = pair();
    let mut packet = protected_frames(&mut server, 0, &frame(0x19, &[123_213]));
    assert!(matches!(
        client.receive(&mut packet, Time(100)),
        Err(ReceiveError::Close(Error::ProtocolViolation))
    ));
    assert!(matches!(client.close_error, Some(Error::ProtocolViolation)));
}

/// Ports quiche frame.rs path_challenge and RFC 9000 sections 19.17 and 8.2.2.
/// Also checks the receive property of tests.rs path_challenge; response output needs an API.
#[test]
#[ignore = "difftest finding PENDING: valid PATH_CHALLENGE is rejected as unsupported"]
fn qframe_path_challenge() {
    let (mut client, mut server) = pair();
    let mut bytes = vec![0x1a];
    bytes.extend_from_slice(b"probe123");
    accept(&mut server, &mut client, 0, &bytes);
    assert!(matches!(server.phase, State::Confirmed));
}

/// Ports quiche frame.rs path_response and RFC 9000 section 19.18.
#[test]
#[ignore = "difftest finding PENDING: PATH_RESPONSE is rejected with a nonstandard transport error"]
fn qframe_path_response() {
    let (mut client, mut server) = pair();
    let mut bytes = vec![0x1b];
    bytes.extend_from_slice(b"response");
    let mut packet = protected_frames(&mut server, 0, &bytes);
    match client.receive(&mut packet, Time(100)) {
        Ok(_) => assert!(matches!(client.phase, State::Confirmed)),
        Err(ReceiveError::Close(Error::ProtocolViolation)) => {
            assert!(matches!(client.close_error, Some(Error::ProtocolViolation)));
        }
        Err(_) => panic!("unmatched PATH_RESPONSE must be accepted or use PROTOCOL_VIOLATION"),
    }
}

/// Ports quiche packet.rs application and RFC 9000 section 17.3.1.
#[test]
fn qpacket_application() {
    let (mut client, mut server) = pair();
    let received = accept(&mut server, &mut client, 7, &[1]);
    assert_eq!(received.number, 7);
    assert!(server.application.is_duplicate(7));
    assert!(matches!(server.phase, State::Confirmed));
}

/// Ports quiche packet.rs pkt_num_encode_decode and RFC 9000 section 17.1.
#[test]
fn qpacket_number_encoding_property() {
    for (acked, number) in [
        (0, 7),
        (0x1000, 0x107f),
        (0x1000, 0x11ff),
        (0x1000, 0x1ffff),
    ] {
        let octets = packet_number_octets(true, acked, number);
        assert!((1..=4).contains(&octets));
        let window = 1u64 << (8 * octets);
        assert!(window > 2 * (number - acked));
        let truncated = number & (window - 1);
        assert_eq!(
            decode_number(Some(number - 1), octets, truncated),
            Some(number)
        );
    }
    assert_eq!(
        decode_number(Some(0x1470_20ff), 2, 0x2171),
        Some(0x1470_2171)
    );
}

/// Ports quiche packet.rs pkt_num_window and RFC 9000 sections 12.3 and 13.1.
#[test]
fn qpacket_duplicate_suppression() {
    let (mut client, mut server) = pair();
    for number in [0, 1, 3, 10, 132] {
        let packet = protected_frames(
            &mut client,
            number,
            &stream_frame(0, 0, b"duplicate", false),
        );
        let mut first = packet.clone();
        assert!(server.receive(&mut first, Time(100)).is_ok());
        let high = server.streams.data_received;
        let mut duplicate = packet;
        assert!(matches!(
            server.receive(&mut duplicate, Time(101)),
            Err(ReceiveError::Discard(Discard::Duplicate))
        ));
        assert_eq!(server.streams.data_received, high);
    }
}

/// Ports quiche packet.rs track_largest_packet_sent and RFC 9000 section 12.3.
#[test]
fn qpacket_sent_numbers_increase() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let mut previous = None;
    for now in 10..13 {
        let mut packet = send_at(&mut client, row, &[7], Time(now));
        let received = server.receive(&mut packet, Time(now + 1)).ok().unwrap();
        if let Some(last) = previous {
            assert!(received.number > last);
        }
        previous = Some(received.number);
        assert!(client.application.next > received.number);
    }
}

struct ChaCha {
    cipher: ChaCha20Poly1305,
    hp: [u8; 32],
}

impl Aead for ChaCha {
    fn seal(&self, nonce: &[u8; NONCE], packet: &mut [u8], header: usize, payload: usize) -> bool {
        let (aad, tail) = packet.split_at_mut(header);
        let (data, tag) = tail.split_at_mut(payload);
        self.cipher
            .seal(nonce, aad, data, tag.try_into().unwrap())
            .is_ok()
    }

    fn open(&self, nonce: &[u8; NONCE], packet: &mut [u8], header: usize, payload: usize) -> bool {
        let (aad, tail) = packet.split_at_mut(header);
        let (data, tag) = tail.split_at_mut(payload);
        self.cipher
            .open(nonce, aad, data, (&*tag).try_into().unwrap())
            .is_ok()
    }

    fn mask(&self, sample: &[u8; SAMPLE]) -> [u8; MASK] {
        ChaCha20Poly1305::header_mask(&self.hp, sample).unwrap()
    }
}

fn chacha_keys() -> (Keys<ChaCha>, ChaCha20Poly1305, [u8; 32]) {
    let (key, iv, hp) = quic::packet_keys::<Sha256, 32>(quic::Version::V1, &[23; 32]).unwrap();
    let cipher = ChaCha20Poly1305::new(&key).unwrap();
    let keys = Keys {
        aead: ChaCha {
            cipher: cipher.clone(),
            hp,
        },
        iv,
        packets: 0,
        limit: 100,
    };
    (keys, cipher, hp)
}

/// Ports quiche packet.rs decrypt_chacha20 and RFC 9001 sections 5.3 and 5.4.4.
#[test]
fn qpacket_decrypt_chacha20() {
    let (keys, cipher, hp) = chacha_keys();
    let number = 0x0001_29ab;
    let mut packet = vec![0x42, 0x01, 0x29, 0xab, 0x01];
    let mut data = [0x01];
    let mut tag = [0; TAG];
    cipher
        .seal(
            &quic::nonce(&keys.iv, number),
            &packet[..4],
            &mut data,
            &mut tag,
        )
        .unwrap();
    packet[4] = data[0];
    packet.extend_from_slice(&tag);
    let sample: &[u8; SAMPLE] = packet[5..21].try_into().unwrap();
    let mask = ChaCha20Poly1305::header_mask(&hp, sample).unwrap();
    quic::protect_header(&mask, &mut packet, 1).unwrap();
    let opened = open_packet(&keys, &mut packet, 1, Some(number - 1), false)
        .ok()
        .unwrap();
    assert_eq!(opened.number, number);
    assert_eq!(opened.reserved, 0);
    assert_eq!(&packet[opened.start..opened.start + opened.payload], &[1]);
}

/// Ports quiche packet.rs encrypt_chacha20 and RFC 9001 sections 5.3 and 5.4.4.
#[test]
fn qpacket_encrypt_chacha20() {
    let (mut keys, cipher, hp) = chacha_keys();
    let number = 0x0001_29ab;
    let mut packet = vec![0; 21];
    packet[..5].copy_from_slice(&[0x42, 0x01, 0x29, 0xab, 1]);
    assert!(matches!(
        seal_packet(&mut keys, &mut packet, 1, 3, 1, number),
        Sealed::Done
    ));
    let sample: &[u8; SAMPLE] = packet[5..21].try_into().unwrap();
    let mask = ChaCha20Poly1305::header_mask(&hp, sample).unwrap();
    let octets = quic::unprotect_header(&mask, &mut packet, 1).unwrap();
    assert_eq!(octets, 3);
    let recovered =
        (u64::from(packet[1]) << 16) | (u64::from(packet[2]) << 8) | u64::from(packet[3]);
    assert_eq!(recovered, number);
    let (aad, tail) = packet.split_at_mut(4);
    let (data, tag) = tail.split_at_mut(1);
    assert!(
        cipher
            .open(
                &quic::nonce(&keys.iv, number),
                aad,
                data,
                (&*tag).try_into().unwrap()
            )
            .is_ok()
    );
    assert_eq!(data, &[1]);
}

/// Ports quiche cid.rs new_dcid_event and RFC 9000 sections 5.1.1 and 5.1.2.
#[test]
fn qcid_new_dcid_event() {
    let (mut client, mut server) = pair();
    client.peer_ids.limit = 2;
    accept(&mut client, &mut server, 0, &new_id(1, 0, 11));
    accept(&mut client, &mut server, 1, &new_id(2, 1, 12));
    assert_eq!(client.peer_ids.retire_prior_to, 1);
    assert!(client.peer_ids.retire_queue[..client.peer_ids.retiring].contains(&0));
    for row in 0..CIDS {
        if client.peer_ids.used[row] {
            assert!(client.peer_ids.sequence[row] >= 1);
        }
    }
    assert!(client.peer_ids.used[client.peer_ids.selected]);
    let mut packet = protected_frames(&mut server, 2, &new_id(3, 0, 13));
    assert!(matches!(
        client.receive(&mut packet, Time(101)),
        Err(ReceiveError::Close(Error::ConnectionIdLimit))
    ));
}

/// Ports quiche cid.rs new_dcid_reordered and RFC 9000 section 19.15.
#[test]
fn qcid_new_dcid_reordered() {
    let (mut client, mut server) = pair();
    client.peer_ids.limit = 2;
    for (number, sequence, prior) in [(0, 2, 1), (1, 3, 2), (2, 4, 3), (3, 1, 0), (4, 1, 0)] {
        accept(
            &mut client,
            &mut server,
            number,
            &new_id(sequence, prior, sequence as u8 + 10),
        );
    }
    assert_eq!(client.peer_ids.retire_prior_to, 3);
    for row in 0..CIDS {
        if client.peer_ids.used[row] {
            assert!(client.peer_ids.sequence[row] >= 3);
        }
    }
    for retired in [0, 1, 2] {
        assert!(client.peer_ids.retire_queue[..client.peer_ids.retiring].contains(&retired));
    }
    assert!(client.peer_ids.used[client.peer_ids.selected]);
}

/// Ports quiche cid.rs new_dcid_partial_retire_prior_to and RFC 9000 section 19.15.
#[test]
fn qcid_partial_retirement_with_a_sequence_gap() {
    let (mut client, mut server) = pair();
    client.peer_ids.limit = 5;
    for (number, sequence) in [(0, 1), (1, 2), (2, 4)] {
        accept(
            &mut client,
            &mut server,
            number,
            &new_id(sequence, 0, sequence as u8 + 10),
        );
    }
    accept(&mut client, &mut server, 3, &new_id(5, 3, 15));
    for row in 0..CIDS {
        if client.peer_ids.used[row] {
            assert!(client.peer_ids.sequence[row] >= 3);
        }
    }
    for sequence in [4, 5] {
        assert!(
            (0..CIDS)
                .any(|row| client.peer_ids.used[row] && client.peer_ids.sequence[row] == sequence)
        );
    }
    for retired in [0, 1, 2] {
        assert!(client.peer_ids.retire_queue[..client.peer_ids.retiring].contains(&retired));
    }
}
