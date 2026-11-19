//! Resumption ticket retention and clock deadlines.

use fictionet_core::{Time, Wake};
use fictionet_engine_tls::tickets::{Lifetime, Tickets};
use fictionet_engine_tls::transport::{ReadState, Session, Transport};

const fn lifetime(issued: u64, validity: u32, authenticated: u64, material: u64) -> Lifetime {
    Lifetime {
        issued_at_ms: issued,
        ticket_lifetime_s: validity,
        authenticated_at_ms: authenticated,
        material_lifetime_ms: material,
    }
}

#[test]
fn deadlines_include_the_last_valid_millisecond() {
    assert_eq!(lifetime(100, 2, 100, 9000).deadline(), Some(Time(2101)));
    assert_eq!(lifetime(100, 2, 0, 2000).deadline(), Some(Time(2001)));
    assert_eq!(
        lifetime(100, u32::MAX, 0, u64::MAX).deadline(),
        Some(Time(604_800_101))
    );
    assert_eq!(lifetime(u64::MAX, 2, u64::MAX, 2000).deadline(), None);
}

#[test]
fn zero_lifetime_consumes_neither_slot_nor_timer() {
    let mut tickets = Tickets::<_, 1>::new();
    let discard = lifetime(100, 0, 100, 10_000);
    let retain = lifetime(100, 1, 100, 10_000);
    assert_eq!(tickets.insert(1, &discard), Ok(false));
    assert_eq!(tickets.get(0), None);
    assert_eq!(tickets.next_expiry(), None);
    assert_eq!(tickets.insert(2, &retain), Ok(true));
    assert_eq!(tickets.insert(3, &discard), Ok(false));
    assert_eq!(tickets.get(0), Some(&2));
    assert_eq!(tickets.next_expiry(), Some(Time(1101)));
}

#[test]
fn tick_expires_tickets_and_slot_reuse_preserves_order() {
    let mut tickets = Tickets::<_, 3>::new();
    tickets.insert(1, &lifetime(0, 3, 0, 10_000)).unwrap();
    tickets.insert(2, &lifetime(0, 1, 0, 10_000)).unwrap();
    tickets.insert(3, &lifetime(0, 2, 0, 10_000)).unwrap();
    assert_eq!(tickets.insert(4, &lifetime(0, 4, 0, 10_000)), Err(4));
    tickets.expire(Time(1000));
    assert_eq!(tickets.get(1), Some(&2));
    tickets.expire(Time(1001));
    assert_eq!(tickets.get(1), Some(&3));
    tickets.insert(4, &lifetime(0, 4, 0, 10_000)).unwrap();
    assert_eq!(tickets.get(2), Some(&4));
    let session = Session { state: 3, tickets };
    let mut engine = Transport::<_, (), 6>::new(session, 1001).unwrap();
    assert_eq!(engine.wake(), Some(Time(2001)));
    assert!(engine.tick(1000));
    assert_eq!(engine.wake(), Some(Time(3001)));
    let ReadState::Open(session) = engine.read_state() else {
        panic!("tick keeps the connection open");
    };
    assert_eq!(session.tickets.get(0), Some(&1));
    assert_eq!(session.tickets.get(1), Some(&4));
    assert_eq!(session.tickets.get(2), None);
    assert!(!engine.tick(u64::MAX));
    assert_eq!(engine.now_ms(), 2001);
    assert_eq!(engine.wake(), Some(Time(3001)));
    engine.transport_failure();
    assert_eq!(engine.wake(), None);
}
