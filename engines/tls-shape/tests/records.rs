//! Checks record protection, reassembly, and send-queue ownership.

use fictionet_core::byte_stream::octets::Octets;
use fictionet_engine_tls_shape::testing::{Checksum, Mask};
use fictionet_engine_tls_shape::*;
use std::sync::Arc;

type Buffer = Arc<[u8]>;
type Conn = Connection<Mask, Checksum, Buffer>;

const fn key(byte: u8) -> Traffic<Mask> {
    Traffic::keyed(
        Epoch::Application(false),
        Mask { key: [byte; 16] },
        [byte ^ 0x5a; NONCE],
        Secret::empty(),
        1 << 24,
    )
}

/// Seals `content` into a fresh buffer and returns the record.
fn sealed(t: &mut Traffic<Mask>, kind: u8, content: &[u8], padding: usize) -> Vec<u8> {
    let mut record = vec![0u8; HEADER + content.len() + 1 + padding + TAG];
    record[HEADER..HEADER + content.len()].copy_from_slice(content);
    let Ok(total) = t.seal(kind, &mut record, content.len(), padding) else {
        panic!("seal failed");
    };
    assert_eq!(total, record.len());
    record
}

#[derive(Default)]
struct Log {
    messages: Vec<(u8, Vec<u8>)>,
    refuse: Option<u8>,
}

impl Handshake for Log {
    fn message(&mut self, kind: u8, body: &[u8]) -> Result<(), u8> {
        if let Some(alert) = self.refuse {
            return Err(alert);
        }
        self.messages.push((kind, body.to_vec()));
        Ok(())
    }
}

fn message(kind: u8, body: &[u8]) -> Vec<u8> {
    let [top, high, middle, low] = u32::try_from(body.len())
        .expect("fixture body length fits in u32")
        .to_be_bytes();
    assert_eq!(top, 0, "fixture body length fits in the handshake header");
    let mut out = vec![kind, high, middle, low];
    out.extend_from_slice(body);
    out
}

#[test]
fn sizes() {
    println!("connection_bytes={}", size_of::<Conn>());
    println!("traffic_bytes={}", size_of::<Traffic<Mask>>());
    println!("schedule_bytes={}", size_of::<Schedule>());
    println!("secret_bytes={}", size_of::<Secret>());
    println!("reassembly_bytes={}", size_of::<Reassembly>());
    println!(
        "send_queue_bytes={}",
        size_of::<fictionet_core::byte_stream::Buffers<Buffer, SEND_SLOTS>>()
    );
    println!("octets_bytes={}", size_of::<Octets<Buffer>>());
    println!("mask_bytes={}", size_of::<Mask>());
}

#[test]
fn seal_then_open_returns_the_content_type_and_bytes() {
    for (len, padding) in [
        (0usize, 0usize),
        (1, 0),
        (1460, 7),
        (16384, 0),
        (100, 16284),
    ] {
        let content: Vec<u8> = (1_u8..=251).cycle().take(len).collect();
        let mut writer = key(3);
        let mut reader = key(3);
        let mut record = sealed(&mut writer, 23, &content, padding);
        assert_eq!(writer.sequence, 1);
        assert_eq!(record[0], 23);
        assert_eq!(&record[1..3], &[3, 3]);
        let declared = usize::from(record[3]) * 256 + usize::from(record[4]);
        assert_eq!(declared, record.len() - HEADER);
        let n = record.len();
        let Ok(opened) = reader.open(&mut record, n) else {
            panic!("open failed");
        };
        assert_eq!(opened.kind, 23);
        assert_eq!(opened.content, len);
        assert_eq!(&record[HEADER..HEADER + len], &content[..]);
        assert_eq!(reader.sequence, 1);
    }
}

#[test]
fn a_changed_octet_fails_authentication() {
    let mut writer = key(9);
    let mut reader = key(9);
    let mut record = sealed(&mut writer, 23, b"hello", 0);
    record[HEADER + 1] ^= 1;
    let n = record.len();
    assert!(matches!(
        reader.open(&mut record, n),
        Err(RecordError::BadMac)
    ));
    assert_eq!(reader.sequence, 0);
    // A record sealed under another sequence number does not open either.
    let mut reader = key(9);
    let _ = sealed(&mut writer, 23, b"one", 0);
    let mut second = sealed(&mut writer, 23, b"two", 0);
    let n = second.len();
    assert!(matches!(
        reader.open(&mut second, n),
        Err(RecordError::BadMac)
    ));
}

#[test]
fn the_record_limit_refuses_and_changes_nothing() {
    let mut writer = key(1);
    writer.limit = 2;
    let _ = sealed(&mut writer, 23, b"a", 0);
    let _ = sealed(&mut writer, 23, b"b", 0);
    let mut record = vec![0u8; 64];
    assert!(matches!(
        writer.seal(23, &mut record, 1, 0),
        Err(RecordError::SequenceLimit)
    ));
    assert_eq!(writer.sequence, 2);
    assert!(record.iter().all(|&b| b == 0));
    let mut reader = key(1);
    reader.limit = 0;
    assert!(matches!(
        reader.open(&mut record, 22),
        Err(RecordError::SequenceLimit)
    ));
}

#[test]
fn limits_are_refused() {
    let mut writer = key(1);
    let mut record = vec![0u8; RECORD_LIMIT + 16];
    assert!(matches!(
        writer.seal(23, &mut record, 16385, 0),
        Err(RecordError::Overflow)
    ));
    assert!(matches!(
        writer.seal(23, &mut record, 16384, 1),
        Err(RecordError::Overflow)
    ));
    let mut short = vec![0u8; 10];
    assert!(matches!(
        writer.seal(23, &mut short, 4, 0),
        Err(RecordError::Room)
    ));
    assert_eq!(writer.sequence, 0);
    let mut plain = Traffic::<Mask>::plaintext();
    plain.limit = 10;
    assert!(matches!(
        plain.seal(22, &mut record, 4, 0),
        Err(RecordError::Plaintext)
    ));
    // A declared length that disagrees with the record is malformed.
    let mut reader = key(1);
    let mut bad = sealed(&mut key(1), 23, b"abc", 0);
    bad[4] ^= 1;
    let n = bad.len();
    assert!(matches!(reader.open(&mut bad, n), Err(RecordError::Header)));
}

#[test]
fn padding_is_removed_and_all_zero_content_is_refused() {
    let mut writer = key(4);
    let mut reader = key(4);
    // Content that itself ends in zeros keeps them: the type octet marks the end.
    let mut record = sealed(&mut writer, 22, &[7, 0, 0], 40);
    let n = record.len();
    let Ok(opened) = reader.open(&mut record, n) else {
        panic!("open failed");
    };
    assert_eq!((opened.kind, opened.content), (22, 3));
    // Type zero with zero content and padding: no nonzero octet at all.
    let mut zero = sealed(&mut writer, 0, &[], 12);
    let n = zero.len();
    assert!(matches!(
        reader.open(&mut zero, n),
        Err(RecordError::AllZero)
    ));
}

#[test]
fn a_message_split_across_many_records_is_assembled_once() {
    let body: Vec<u8> = (0_u8..253).cycle().take(70_000).collect();
    let bytes = message(11, &body);
    let mut r = Reassembly::new(MESSAGE_LIMIT);
    let mut hash = Checksum { sum: 0, count: 0 };
    let mut log = Log::default();
    let mut at = 0;
    for size in [1usize, 2, 1, 3, 100, 16384].iter().cycle() {
        if at >= bytes.len() {
            break;
        }
        let end = (at + size).min(bytes.len());
        assert!(r.deliver(&mut hash, &mut log, &bytes, at, end).is_ok());
        at = end;
        if at < bytes.len() {
            assert!(r.held() <= bytes.len());
            assert_eq!(log.messages, [] as [(u8, Vec<u8>); 0]);
        }
    }
    assert_eq!(log.messages.len(), 1);
    assert_eq!(log.messages[0].0, 11);
    assert_eq!(log.messages[0].1, body);
    assert!(r.is_empty());
    assert_eq!(r.held(), 0);
    assert_eq!(hash.count, bytes.len() as u64);
}

#[test]
fn several_messages_in_one_record_and_record_boundaries() {
    let mut record = message(8, &[1, 2, 3]);
    record.extend(message(11, &[]));
    record.extend(message(20, &[9; 32]));
    let mut r = Reassembly::new(1000);
    let mut hash = Checksum { sum: 0, count: 0 };
    let mut log = Log::default();
    assert!(
        r.deliver(&mut hash, &mut log, &record, 0, record.len())
            .is_ok()
    );
    let kinds: Vec<u8> = log.messages.iter().map(|m| m.0).collect();
    assert_eq!(kinds, vec![8, 11, 20]);
    assert_eq!(hash.count, record.len() as u64);
    // Finished followed by more octets in the same record breaks section 5.1.
    let mut bad = message(20, &[9; 32]);
    bad.extend(message(4, &[1]));
    let mut r = Reassembly::new(1000);
    let mut log = Log::default();
    assert!(matches!(
        r.deliver(&mut hash, &mut log, &bad, 0, bad.len()),
        Err(HandshakeError::Boundary)
    ));
    // A handler refusal carries its alert.
    let mut log = Log {
        refuse: Some(50),
        ..Log::default()
    };
    let ok = message(8, &[]);
    assert!(matches!(
        r.deliver(&mut hash, &mut log, &ok, 0, ok.len()),
        Err(HandshakeError::Rejected(50))
    ));
}

#[test]
fn an_oversize_message_is_refused_from_its_header() {
    let mut r = Reassembly::new(1000);
    let mut hash = Checksum { sum: 0, count: 0 };
    let mut log = Log::default();
    let header = [11u8, 0, 3, 233];
    assert!(matches!(
        r.deliver(&mut hash, &mut log, &header, 0, 4),
        Err(HandshakeError::TooLong)
    ));
    // Across records: the header arrives in pieces, and nothing of the body is kept.
    let mut r = Reassembly::new(1000);
    assert!(r.deliver(&mut hash, &mut log, &header, 0, 2).is_ok());
    assert!(matches!(
        r.deliver(&mut hash, &mut log, &header, 2, 4),
        Err(HandshakeError::TooLong)
    ));
    assert_eq!(r.body, [] as [u8; 0]);
}

#[test]
fn the_send_queue_refuses_when_full_and_keeps_ownership() {
    let mut conn = Conn::new(Side::Client, Checksum { sum: 0, count: 0 }, MESSAGE_LIMIT);
    assert!(conn.take_record().is_none());
    for i in 0..u8::try_from(SEND_SLOTS).expect("fixture tags fit in a byte") {
        let buffer: Buffer = Arc::from(vec![i; 100]);
        assert!(conn.queue_record(Octets::new(buffer)).is_ok());
    }
    let extra: Buffer = Arc::from(vec![7u8; 100]);
    let Err(refused) = conn.queue_record(Octets::new(extra.clone())) else {
        panic!("full queue accepted");
    };
    assert_eq!(refused.bytes(), &extra[..]);
    assert_eq!(Arc::strong_count(&extra), 2);
    let first = conn.take_record().expect("first queued record");
    assert_eq!(first.bytes()[0], 0);
}

#[test]
fn a_connection_receives_plain_then_protected_records() {
    let mut conn = Conn::new(Side::Client, Checksum { sum: 0, count: 0 }, MESSAGE_LIMIT);
    let mut log = Log::default();
    let hello = message(2, &[5; 40]);
    let [high, low] = u16::try_from(hello.len())
        .expect("fixture hello fits in a record")
        .to_be_bytes();
    let mut plain = vec![22, 3, 3, high, low];
    plain.extend(&hello);
    let n = plain.len();
    assert!(matches!(
        conn.receive(&mut log, &mut plain, n),
        Ok(Received::Handshake)
    ));
    conn.read = key(6);
    let mut peer = key(6);
    let mut rec = sealed(&mut peer, 22, &message(8, &[0, 0]), 3);
    let n = rec.len();
    assert!(matches!(
        conn.receive(&mut log, &mut rec, n),
        Ok(Received::Handshake)
    ));
    let mut data = sealed(&mut peer, 23, b"application", 0);
    let n = data.len();
    match conn.receive(&mut log, &mut data, n) {
        Ok(Received::Application { start, len }) => {
            assert_eq!(&data[start..start + len], b"application");
        }
        _ => panic!("no application data"),
    }
    let mut alert = sealed(&mut peer, 21, &[1, 0], 0);
    let n = alert.len();
    assert!(matches!(
        conn.receive(&mut log, &mut alert, n),
        Ok(Received::Alert {
            level: 1,
            description: 0
        })
    ));
    assert_eq!(log.messages.len(), 2);
    assert_eq!(conn.read.sequence, 3);
}
