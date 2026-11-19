//! TLS record framing and handshake reassembly boundaries.

use fictionet_core::{Piece, Source};
use fictionet_engine_tls::handshake::{
    Epoch, Error, Fragment, MessageFragment, Reassembly, Receiver, ends_record,
};
use fictionet_engine_tls::record::{
    Aead, FrameError, HEADER, Header, NONCE, ProtectError, Traffic, UsageLimit, decode, nonce,
};
use fictionet_proto_tls::body::Body;

#[test]
fn framing_preserves_raw_type_and_version() {
    assert_eq!(
        decode(&[255, 0, 254, 0, 2, 3, 4]),
        Ok(Header {
            kind: 255,
            version: 254,
            length: 2,
        })
    );
    assert_eq!(decode(&[23, 3, 3, 65, 1]), Err(FrameError::Overflow));
    assert_eq!(decode(&[23, 3, 3, 0, 1]), Err(FrameError::Length));
    assert_eq!(decode(&[23, 3, 3, 0]), Err(FrameError::Length));
}

struct Tag(usize);

impl Aead for Tag {
    fn expansion(&self) -> usize {
        self.0
    }

    fn seal(&self, nonce: &[u8; NONCE], record: &mut [u8], inner: usize) {
        let (clear, tag) = record.split_at_mut(HEADER + inner);
        let sum = clear.iter().fold(nonce[11], |sum, b| sum.wrapping_add(*b));
        assert_eq!(tag.len(), self.0);
        tag.fill(sum);
    }

    fn open(&self, nonce: &[u8; NONCE], record: &mut [u8], inner: usize) -> bool {
        let (clear, tag) = record.split_at(HEADER + inner);
        let sum = clear.iter().fold(nonce[11], |sum, b| sum.wrapping_add(*b));
        assert_eq!(tag.len(), self.0);
        tag.iter().all(|&b| b == sum)
    }
}

fn roundtrip(expansion: usize) {
    let mut write = Traffic::new(Tag(expansion), [0; NONCE], UsageLimit::Records(3)).unwrap();
    let mut read = Traffic::new(Tag(expansion), [0; NONCE], UsageLimit::Records(3)).unwrap();
    let mut wire = [0xFF; 512];
    wire[HEADER..HEADER + 3].copy_from_slice(&[1, 2, 0]);
    let total = write.seal(23, &mut wire, 3, 7).unwrap();
    assert_eq!(total, HEADER + expansion + 11);
    assert_eq!(decode(&wire[..total]).unwrap().length, expansion + 11);
    assert!(wire[total..].iter().all(|&b| b == 0xFF));
    let mut backing = Vec::from([0xCA, 0xFE]);
    backing.extend_from_slice(&wire[..total]);
    let original = backing.as_ptr();
    let mut owned = Piece::new(backing);
    Source::<u8>::skip(&mut owned, 2);
    let (kind, clear) = read.open_owned(owned).unwrap();
    assert_eq!(kind, 23);
    assert_eq!(clear.as_ref(), &[1, 2, 0]);
    assert_eq!(clear.start(), 2 + HEADER);
    assert_eq!(clear.buffer().as_ptr(), original);
    assert_eq!(read.next_sequence(), Some(1));

    let before = wire;
    assert_eq!(
        write.seal(23, &mut wire, 3, 7),
        Err(ProtectError::SequenceLimit)
    );
    assert_eq!(wire, before);
    assert_eq!(write.next_sequence(), Some(1));
    let total = write.seal(22, &mut wire, 3, 0).unwrap();
    assert_eq!(read.open(&mut wire[..total]).unwrap().kind, 22);
    let before = wire;
    assert_eq!(
        write.seal(22, &mut wire, 3, 0),
        Err(ProtectError::SequenceLimit)
    );
    assert_eq!(wire, before);
    assert_eq!(write.next_sequence(), Some(2));
    wire[HEADER..HEADER + 2].copy_from_slice(&[2, 80]);
    let total = write.seal(21, &mut wire, 2, 0).unwrap();
    assert_eq!(read.open(&mut wire[..total]).unwrap().kind, 21);
    assert_eq!(read.next_sequence(), Some(3));
    assert!(!write.write_available(21));
}

#[test]
fn preserving_backing_and_the_last_control_record() {
    roundtrip(8);
    roundtrip(16);
    roundtrip(255);
    assert!(Traffic::new(Tag(256), [0; NONCE], UsageLimit::SequenceSpace).is_none());
}

#[test]
fn tag_failure_leaves_record_and_sequence_for_fallback() {
    let mut read = Traffic::new(Tag(16), [0; NONCE], UsageLimit::SequenceSpace).unwrap();
    let mut wire = [
        23, 3, 3, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ];
    let before = wire;
    assert_eq!(read.open(&mut wire), Err(ProtectError::BadMac));
    assert_eq!(wire, before);
    assert_eq!(read.next_sequence(), Some(0));
    let mut backing = Vec::from([0xAA, 0xBB]);
    backing.extend_from_slice(&before);
    backing.push(0xCC);
    let stored_at = backing.as_ptr();
    let mut owned = Piece::new(backing);
    Source::<u8>::skip(&mut owned, 2);
    owned.truncate(before.len());
    let (reason, retained) = read.open_owned(owned).unwrap_err();
    assert_eq!(reason, ProtectError::BadMac);
    assert_eq!(retained.start(), 2);
    assert_eq!(retained.buffer().as_ptr(), stored_at);
    assert_eq!(retained.as_ref(), &before);
    assert_eq!(retained.buffer()[..2], [0xAA, 0xBB]);
    assert_eq!(retained.buffer()[2 + before.len()], 0xCC);
    assert_eq!(read.next_sequence(), Some(0));
    wire[HEADER..].fill(45);
    assert_eq!(read.open(&mut wire), Err(ProtectError::AllZero));
    assert_eq!(read.next_sequence(), Some(0));
    assert_eq!(
        nonce(&[0xFF; NONCE], 0x0123_4567_89AB_CDEF),
        [255, 255, 255, 255, 254, 220, 186, 152, 118, 84, 50, 16]
    );
}

#[test]
fn whole_and_fragmented_messages_have_the_same_bytes() {
    let data = [11, 0, 0, 4, 1, 2, 3, 4];
    for split in 1..data.len() {
        let mut input = Reassembly::new(Vec::with_capacity(8));
        assert_eq!(input.next(&data[..split], 0), Ok(Fragment::Pending));
        assert_eq!(input.pending(), &data[..split]);
        assert_eq!(
            input.next(&data[split..], 0),
            Ok(Fragment::Assembled {
                end: data.len() - split,
            })
        );
        assert_eq!(input.pending(), data);
        assert_eq!(input.next(&[], 0), Err(Error::Undrained));
        input.clear();
        assert_eq!(input.pending(), []);
        assert_eq!(input.next(&data, 0), Ok(Fragment::Direct { end: 8 }));
        assert_eq!(input.pending(), []);
    }
}

#[test]
fn header_precedes_body_storage_and_boundary_follows_decoding() {
    let mut input = Reassembly::new(Vec::new());
    let mut large = vec![7; 70_004];
    large[..4].copy_from_slice(&[11, 1, 17, 112]);
    assert_eq!(input.next(&large[..3], 0), Ok(Fragment::Pending));
    assert_eq!(input.next(&large[3..4], 0), Ok(Fragment::Pending));
    assert_eq!(input.pending(), &large[..4]);
    let (fragments, tail) = large[4..].as_chunks::<1460>();
    for record in fragments {
        assert_eq!(input.next(record, 0), Ok(Fragment::Pending));
    }
    assert_eq!(
        input.next(tail, 0),
        Ok(Fragment::Assembled { end: tail.len() })
    );
    assert_eq!(input.pending(), large);
    input.clear();
    assert!(ends_record(20));
    assert_eq!(
        input.next(&[20, 0, 0, 1, 7, 8], 0),
        Ok(Fragment::Direct { end: 5 })
    );
    assert_eq!(input.pending(), []);
    assert_eq!(input.next(&[20, 0], 0), Ok(Fragment::Pending));
    assert_eq!(
        input.next(&[0, 1, 7, 8], 0),
        Ok(Fragment::Assembled { end: 3 })
    );
    assert_eq!(input.pending(), &[20, 0, 0, 1, 7]);
}

#[test]
fn handshake_alert_precedence_uses_the_complete_body_in_both_storage_paths() {
    let mut hello = vec![1, 0, 0, 54, 3, 3];
    hello.extend_from_slice(&[0; 32]);
    hello.extend_from_slice(&[0, 0, 2, 0x13, 1, 1, 0]);
    hello.extend_from_slice(&[0, 11, 0, 43, 0, 3, 2, 3, 4, 0, 23, 0, 0]);
    assert_eq!(hello.len(), 58);
    let mut receiver = Receiver::new(Vec::new());
    assert!(matches!(
        receiver.next_message(&hello, 0, Epoch::Plaintext),
        Ok(MessageFragment::Direct {
            body: Body::ClientHello(_),
            end: 58
        })
    ));

    let malformed = [1, 0, 0, 1, 0, 20];
    hello.push(20);
    for (record, expected_alert) in [(&hello[..], 10), (&malformed[..], 50)] {
        assert!(matches!(
            receiver.next_message(record, 0, Epoch::Plaintext),
            Ok(MessageFragment::Alert(code)) if code == expected_alert
        ));
        assert!(matches!(
            receiver.next_message(&record[..2], 0, Epoch::Plaintext),
            Ok(MessageFragment::Pending)
        ));
        assert!(matches!(
            receiver.next_message(&record[2..], 0, Epoch::Plaintext),
            Ok(MessageFragment::Alert(code)) if code == expected_alert
        ));
        assert_eq!(receiver.pending(), &record[..record.len() - 1]);
        receiver.clear();
    }
}

#[test]
fn a_partial_handshake_cannot_cross_read_epochs() {
    let mut receiver = Receiver::new(Vec::new());
    assert!(matches!(
        receiver.next_message(&[24, 0, 0, 1], 0, Epoch::Application(false)),
        Ok(MessageFragment::Pending)
    ));
    assert!(matches!(
        receiver.next_message(&[0], 0, Epoch::Application(true)),
        Ok(MessageFragment::Alert(10))
    ));
    assert_eq!(receiver.pending(), &[24, 0, 0, 1]);
    assert!(matches!(
        receiver.next_message(&[0], 0, Epoch::Application(false)),
        Ok(MessageFragment::Assembled {
            end: 1,
            body: Body::KeyUpdate(0)
        })
    ));
}
