#![allow(dead_code)]

use fictionet_core::Time;
use fictionet_engine_quic_shape::testing::Mask;
use fictionet_engine_quic_shape::*;

pub type Conn = Connection<Mask>;

pub fn config(role: Role, local: u8, peer: u8) -> Config {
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

pub fn connection(config: &Config) -> Conn {
    let client = matches!(config.role, Role::Client);
    Conn::new(
        config,
        Mask {
            key: [if client { 5 } else { 3 }; 16],
        },
        [if client { 9 } else { 7 }; NONCE],
        Mask {
            key: [if client { 3 } else { 5 }; 16],
        },
        [if client { 7 } else { 9 }; NONCE],
    )
    .unwrap()
}

pub fn pair() -> (Conn, Conn) {
    pair_with(|_| {}, |_| {})
}

/// A client and a server whose configurations `client` and `server` adjust
/// before the connections start.
pub fn pair_with(
    client: impl FnOnce(&mut Config),
    server: impl FnOnce(&mut Config),
) -> (Conn, Conn) {
    let mut client_config = config(Role::Client, 1, 2);
    client(&mut client_config);
    let mut server_config = config(Role::Server, 2, 1);
    server(&mut server_config);
    (connection(&client_config), connection(&server_config))
}

pub fn frame(kind: u64, fields: &[u64]) -> Vec<u8> {
    let mut bytes = vec![0; 8 * (fields.len() + 1)];
    let mut at = write_varint(&mut bytes, 0, kind);
    for &field in fields {
        at = write_varint(&mut bytes, at, field);
    }
    bytes.truncate(at);
    bytes
}

pub fn stream_frame(id: u64, offset: u64, data: &[u8], fin: bool) -> Vec<u8> {
    let mut bytes = frame(
        if fin { 0x0f } else { 0x0e },
        &[id, offset, data.len() as u64],
    );
    bytes.extend_from_slice(data);
    bytes
}

pub fn ack_frame(largest: u64, first: u64, ranges: &[(u64, u64)]) -> Vec<u8> {
    let mut bytes = frame(2, &[largest, 0, ranges.len() as u64, first]);
    for &(gap, length) in ranges {
        let mut tail = vec![0; 16];
        let at = write_varint(&mut tail, 0, gap);
        let at = write_varint(&mut tail, at, length);
        bytes.extend_from_slice(&tail[..at]);
    }
    bytes
}

pub fn protected_frames(sender: &mut Conn, number: u8, frames: &[u8]) -> Vec<u8> {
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
            u64::from(number)
        ),
        Sealed::Done
    ));
    packet
}

pub fn send_at(conn: &mut Conn, row: usize, bytes: &[u8], now: Time) -> Vec<u8> {
    let mut packet = vec![0; 1452];
    let length = match conn.send_stream(&mut packet, row, bytes, false, now) {
        Ok(length) => length,
        Err(_) => panic!("stream send refused"),
    };
    packet.truncate(length);
    packet
}
