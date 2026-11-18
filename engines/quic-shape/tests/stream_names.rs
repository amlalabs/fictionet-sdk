use fictionet_core::{Holds, Source};
use fictionet_engine_quic_shape::stream::{
    Direction, Frame, Input, LocalOpen, Names, PeerAdmission,
};

#[test]
fn peer_admission_reports_implicit_opens_in_order() {
    let mut names = Names::new(4).unwrap();
    let input: Input<[u8; 0]> = Input::Receive(Frame::StreamDataBlocked(9, 0));
    let (id, sending) = input.peer_name().unwrap();
    let PeerAdmission::New(mut batch) = names.prepare(false, id, sending) else {
        panic!("expected server-initiated bidirectional names");
    };
    assert!(names.commit(&batch));
    assert!(!names.commit(&batch));
    assert!(batch.holds());
    assert_eq!(batch.next(), Some(1));
    assert_eq!(batch.next(), Some(5));
    assert_eq!(batch.next(), Some(9));
    assert!(!batch.holds());
    assert_eq!(batch.next(), None);
    assert!(matches!(
        names.prepare(false, 5, false),
        PeerAdmission::Existing
    ));
}

#[test]
fn direction_and_limits_are_checked_before_advancing() {
    let mut names = Names::new(1).unwrap();
    assert!(matches!(
        names.prepare(false, 3, true),
        PeerAdmission::StreamState
    ));
    assert!(matches!(
        names.prepare(false, 7, false),
        PeerAdmission::StreamLimit
    ));
    assert!(matches!(
        names.prepare(false, 1 << 62, false),
        PeerAdmission::Encoding
    ));
    assert!(matches!(
        names.prepare(false, 3, false),
        PeerAdmission::New(_)
    ));
    assert!(names.extend(2));
    assert!(names.extend(0));
    assert!(!names.extend((1 << 60) + 1));
    assert!(matches!(
        names.prepare(false, 7, false),
        PeerAdmission::New(_)
    ));
    assert!(matches!(
        names.prepare(false, 11, false),
        PeerAdmission::StreamLimit
    ));
}

#[test]
fn local_open_reports_exhaustion_until_credit_arrives() {
    let mut names = Names::new(2).unwrap();
    assert!(matches!(
        names.prepare(true, 3, true),
        PeerAdmission::StreamState
    ));
    assert!(matches!(
        names.open(true, false, Direction::Uni),
        LocalOpen::Opened(3)
    ));
    assert!(matches!(
        names.open(true, false, Direction::Uni),
        LocalOpen::Opened(7)
    ));
    assert!(matches!(
        names.open(true, false, Direction::Uni),
        LocalOpen::Blocked(2)
    ));
    assert!(names.extend(3));
    assert!(matches!(
        names.open(true, false, Direction::Uni),
        LocalOpen::Opened(11)
    ));
    assert!(matches!(
        names.prepare(true, 7, true),
        PeerAdmission::Existing
    ));
    assert!(matches!(
        names.open(true, true, Direction::Uni),
        LocalOpen::Closed
    ));
}

#[test]
fn maximum_peer_identifier_drains_without_wrapping() {
    let mut names = Names::new(1 << 60).unwrap();
    let last = (1 << 62) - 1;
    let PeerAdmission::New(batch) = names.prepare(false, last - 4, false) else {
        panic!("expected the first batch");
    };
    assert!(names.commit(&batch));
    let PeerAdmission::New(mut batch) = names.prepare(false, last, false) else {
        panic!("expected the last name");
    };
    assert!(names.commit(&batch));
    assert_eq!(batch.next(), Some(last));
    assert_eq!(batch.next(), None);
    assert!(matches!(
        names.prepare(false, last, false),
        PeerAdmission::Existing
    ));
}
