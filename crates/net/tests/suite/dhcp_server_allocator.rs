//! A DHCP server on an allocator of the program: where its memory comes from,
//! and what a failed build leaves behind.

use std::net::Ipv4Addr;

use fictionet_core::{Address, Cidr, Time};
use fictionet_engine_dhcp::server::{
    Authority, Binding, BindingError, BuildError, Limits, Param, Pool, Server,
};

use super::allocator::Ledger;

/// The tables: bindings, offers, declined addresses, places, a reply's joined
/// options, pools and parameters, and the octets of the lists.
const BLOCKS: usize = 8;

const LIMITS: Limits = Limits {
    leases: 2,
    offers: 2,
    declined: 1,
};

const PARAMETERS: [Param<'static>; 1] = [Param {
    code: 15,
    value: b"example.net",
}];

fn pools() -> [Pool; 1] {
    [Pool {
        network: Cidr::new(Address::V4([192, 0, 2, 0]), 24).expect("a prefix"),
        server_address: Ipv4Addr::new(192, 0, 2, 1),
        first: Ipv4Addr::new(192, 0, 2, 10),
        last: Ipv4Addr::new(192, 0, 2, 20),
        authority: Authority::Extends,
        renewal_time: None,
        rebinding_time: None,
    }]
}

#[test]
fn every_table_comes_from_the_allocator_and_goes_back() {
    let ledger = Ledger::new(usize::MAX);
    let server = Server::builder(LIMITS, &pools())
        .parameters(&PARAMETERS)
        .allocator(&ledger)
        .build(Time::ZERO)
        .unwrap();
    assert_eq!(ledger.live(), BLOCKS);
    drop(server);
    assert_eq!(ledger.live(), 0);
}

#[test]
fn a_refusal_at_any_request_gives_everything_back() {
    for room in 0..BLOCKS {
        let ledger = Ledger::new(room);
        let refused = Server::builder(LIMITS, &pools())
            .parameters(&PARAMETERS)
            .allocator(&ledger)
            .build(Time::ZERO);
        assert_eq!(refused.err(), Some(BuildError::Allocation), "after {room}");
        assert_eq!((ledger.granted.get(), ledger.live()), (room, 0));
    }
}

#[test]
fn a_wrong_setting_gives_everything_back() {
    let ledger = Ledger::new(usize::MAX);
    let refused = Server::builder(LIMITS, &pools())
        .parameters(&PARAMETERS)
        .bindings(&[Binding::EMPTY])
        .allocator(&ledger)
        .build(Time::ZERO);
    let error = BindingError::Address;
    assert_eq!(refused.err(), Some(BuildError::Binding { row: 0, error }));
    assert_eq!((ledger.granted.get(), ledger.live()), (BLOCKS, 0));
}
