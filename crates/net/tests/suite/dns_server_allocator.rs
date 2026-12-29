//! A DNS server on an allocator of the program: where its memory comes from,
//! and what a refusal leaves behind.

use fictionet_engine_dns::responder::{BuildError, Limits, Server};

use super::allocator::Ledger;

/// The tables: zones, records, blocked names, their octets, and a reply's
/// octets and records.
const BLOCKS: usize = 6;

const LIMITS: Limits = Limits {
    zones: 1,
    records: 8,
    blocked: 1,
    octets: 512,
    reply_records: 8,
};

#[test]
fn every_table_comes_from_the_allocator_and_goes_back() {
    let ledger = Ledger::new(usize::MAX);
    let server = Server::builder(LIMITS).allocator(&ledger).build().unwrap();
    assert_eq!(ledger.live(), BLOCKS);
    let copy = server.clone();
    assert_eq!(ledger.live(), 2 * BLOCKS);
    drop(server);
    drop(copy);
    assert_eq!(ledger.live(), 0);
}

#[test]
fn a_refusal_at_any_request_gives_everything_back() {
    for room in 0..BLOCKS {
        let ledger = Ledger::new(room);
        let refused = Server::builder(LIMITS).allocator(&ledger).build();
        assert_eq!(refused.err(), Some(BuildError::Allocation), "after {room}");
        assert_eq!((ledger.granted.get(), ledger.live()), (room, 0));
    }
    let ledger = Ledger::new(BLOCKS);
    assert!(Server::builder(LIMITS).allocator(&ledger).build().is_ok());
}
