use fictionet_core::{Holds, Source};
use fictionet_engine_tls::transport::{Effect, ReadState, Transport};

#[test]
fn unauthenticated_read_end_replaces_pending_output() {
    let mut t = Transport::<_, _, 6>::new([91; 32], 700).unwrap();
    for value in 0..6 {
        assert_eq!(t.emit(value), Ok(()));
    }
    assert_eq!(t.emit(7), Err(7));
    t.transport_end();
    assert_eq!(t.now_ms(), 700);
    assert!(matches!(t.read_state(), ReadState::Failed));
    assert_eq!(t.emit(8), Err(8));
    t.transport_failure();
    assert!(t.holds());
    assert!(matches!(t.next(), Some(Effect::TruncatedEnd)));
    assert!(matches!(t.next(), Some(Effect::Failed(80))));
    assert!(matches!(t.next(), Some(Effect::CloseWrite)));
    t.transport_end();
    assert!(!t.holds());
    assert!(t.next().is_none());
}

#[test]
fn authenticated_read_end_leaves_queued_writes_and_write_failure_is_directional() {
    let mut t = Transport::<_, _, 6>::new([5; 32], 0).unwrap();
    t.emit(93).unwrap();
    t.emit(91).unwrap();
    t.close_read();
    t.transport_end();
    assert!(matches!(t.read_state(), ReadState::Closed(secret) if secret == &[5; 32]));
    assert!(matches!(t.next(), Some(Effect::Protocol(93))));
    t.transport_failure();
    assert!(matches!(t.next(), Some(Effect::Failed(80))));
    assert!(matches!(t.next(), Some(Effect::CloseWrite)));
    assert!(t.next().is_none());
}
