use std::sync::Arc;

use fictionet_core::{Piece, Source};
use fictionet_engine_quic_shape::stream::{control::SendLimits, send::SendBuffer};

fn limits(slots: usize, bytes: usize, segment: usize, backing: usize) -> SendLimits {
    SendLimits {
        slots,
        bytes,
        segment,
        backing,
    }
}

#[test]
fn write_admission_returns_the_original_range() {
    let mut send = SendBuffer::new(limits(3, 8, 4, 16)).unwrap();
    let buffer: Arc<[u8]> = Arc::from([0, 1, 2, 3, 4, 5, 6, 7]);
    let mut span = Piece::new(buffer.clone());
    span.skip(1);
    span.truncate(4);
    assert!(send.write(span.clone()).is_ok());
    span.skip(1);
    assert!(send.write(span.clone()).is_ok());
    assert!(!send.room());

    let mut two = span.clone();
    two.truncate(2);
    let refused = send.write(two.clone()).unwrap_err();
    assert_eq!(send.end(), 7);
    assert_eq!(refused.start(), 2);
    assert_eq!(refused.as_ref(), &[2, 3]);
    assert!(Arc::ptr_eq(refused.buffer(), &buffer));

    let mut one = two.clone();
    one.truncate(1);
    assert!(send.write(one.clone()).is_ok());
    assert!(send.write(one.clone()).is_err());
    assert!(send.write(Piece::new(buffer.clone())).is_err());
    let mut oversized = Piece::new(Arc::from([0; 17]));
    oversized.truncate(1);
    assert!(send.write(oversized.clone()).is_err());
    assert_eq!(send.end(), 8);

    send.acknowledge(2, 2);
    send.acknowledge(2, 2);
    assert!(send.write(two.clone()).is_err());
    send.acknowledge(0, 2);
    assert!(send.room());
    assert!(send.write(oversized).is_err());
    assert!(send.write(Piece::new(buffer)).is_err());
    assert!(send.write(two).is_ok());
    assert_eq!(send.end(), 10);
    let retained = Arc::strong_count(one.buffer());
    assert!(send.finish());
    assert!(!send.finish());
    assert_eq!(Arc::strong_count(one.buffer()), retained);
    assert!(!send.room());
    assert!(send.write(one.clone()).is_err());
    send.abandon();
    assert!(!send.room());
    assert!(!send.finish());
    assert!(send.write(one).is_err());
    assert_eq!(send.end(), 10);
}

#[test]
fn reordered_ack_ranges_release_whole_owners_across_bitmap_words() {
    let mut send = SendBuffer::new(limits(3, 390, 130, 130)).unwrap();
    let first: Arc<[u8]> = Arc::from([1; 130]);
    let second: Arc<[u8]> = Arc::from([2; 130]);
    let third: Arc<[u8]> = Arc::from([3; 130]);
    for item in [&first, &second, &third] {
        assert!(send.write(Piece::new(item.clone())).is_ok());
    }

    // Complete the middle write out of order. The adjacent owners remain.
    send.acknowledge(192, 68);
    send.acknowledge(130, 62);
    assert_eq!(Arc::strong_count(&first), 2);
    assert_eq!(Arc::strong_count(&second), 1);
    assert_eq!(Arc::strong_count(&third), 2);
    assert!(send.room());
    assert!(send.write(Piece::new(second.clone())).is_ok());

    // Cross the 64-bit word boundary and the boundary between writes.
    send.acknowledge(64, 65);
    send.acknowledge(63, 66);
    send.acknowledge(129, 132);
    assert_eq!(Arc::strong_count(&first), 2);
    send.acknowledge(0, 63);
    assert_eq!(Arc::strong_count(&first), 1);
    send.acknowledge(261, u64::MAX);
    assert_eq!(Arc::strong_count(&second), 1);
    assert_eq!(Arc::strong_count(&third), 1);
    assert_eq!(send.end(), 520);
    assert!(send.room());
}

#[test]
fn repair_stops_at_acknowledged_bytes_and_owner_boundaries() {
    let mut send = SendBuffer::new(limits(3, 390, 130, 132)).unwrap();
    let backing = [42; 132];
    let mut first = Piece::new(backing.as_slice());
    first.skip(2);
    send.write(first).unwrap();
    send.write(Piece::new(&[13; 130][..])).unwrap();
    send.write(Piece::new(&[17; 130][..])).unwrap();

    // Two adjacent transmissions in the first owner. The latter is ACKed
    // before recovery asks to resend starting at the former's offset.
    send.acknowledge(65, 65);
    let repair = send.repair(0, 130, 130);
    assert_eq!(repair, &[42; 65]);
    assert_eq!(repair.as_ptr(), backing[2..].as_ptr());
    assert_eq!(send.repair(63, 130, 130), &[42; 2]);
    assert_eq!(send.repair(0, 61, 130), &[42; 61]);
    assert_eq!(send.repair(0, 130, 60), &[42; 60]);
    assert!(send.repair(65, 130, 130).is_empty());
    assert!(send.repair(0, 130, 0).is_empty());
    assert!(send.repair(1, 1, 130).is_empty());

    // Complete the first owner with a late ACK. The adjacent writes do not
    // take its place in the repair and cannot be combined with one another.
    send.acknowledge(0, 65);
    assert!(send.repair(0, 260, 260).is_empty());
    assert_eq!(send.repair(130, 390, 390), &[13; 130]);
    send.write(Piece::new(&[19; 130][..])).unwrap();
    assert_eq!(send.repair(390, 520, 130), &[19; 130]);
}

#[test]
fn repair_next_skips_acked_prefixes_and_released_owners() {
    let first = [11; 130];
    let middle = [22; 130];
    let last = [33; 130];
    let mut send = SendBuffer::new(limits(3, 390, 130, 130)).unwrap();
    for backing in [&first, &middle, &last] {
        send.write(Piece::new(backing.as_slice())).unwrap();
    }
    send.acknowledge(0, 65);
    send.acknowledge(67, 193);

    let (offset, bytes) = send.repair_next(0, 390, 130).unwrap();
    assert_eq!(offset, 65);
    assert_eq!(bytes, &[11; 2]);
    assert_eq!(bytes.as_ptr(), first[65..].as_ptr());
    assert_eq!(send.repair_next(0, 390, 1), Some((65, &first[65..66])));
    assert_eq!(send.repair_next(0, 66, 130), Some((65, &first[65..66])));
    assert_eq!(send.repair_next(67, 263, 130), Some((260, &last[..3])));
    assert_eq!(send.repair_next(67, 260, 130), None);
    assert_eq!(send.repair_next(0, 65, 130), None);
    assert_eq!(send.repair_next(0, 390, 0), None);

    send.acknowledge(65, 2);
    send.write(Piece::new(middle.as_slice())).unwrap();
    assert_eq!(send.repair_next(0, 390, 130), Some((260, &last[..])));
    assert_eq!(send.repair_next(389, 520, 130), Some((389, &last[129..])));
    assert_eq!(send.repair_next(390, 520, 130), Some((390, &middle[..])));
}
