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
