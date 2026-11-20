//! Route tables and routers: capacity refusals, removal, longest-prefix
//! matches and aggregates that more specific routes cover.

use fictionet_core::Source;
use fictionet_core::net::Address;
use fictionet_core::routes::{
    Action, Host4, Prefix, Route, RouteTable, Router, may_send4, receive4,
};

#[derive(Clone, Copy)]
struct List<'a, T>(&'a [T]);

impl<T: Copy> Source<T> for List<'_, T> {
    fn next(&mut self) -> Option<T> {
        let (first, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(*first)
    }
}

const fn prefix(address: Address, length: u8) -> Prefix {
    Prefix::new(address, length).unwrap()
}

const fn forward(address: Address, length: u8, hop: u8) -> Route<u8> {
    Route {
        prefix: prefix(address, length),
        action: Action::Forward(hop),
    }
}

#[test]
fn zero_capacity_accepts_empty_configuration_and_refuses_every_row() {
    let row = forward(Address::V4(0), 0, 1);
    let mut table: RouteTable<u8, 0> = RouteTable::new();
    assert!(table.is_empty());
    assert!(!table.insert(row));
    table.erase(usize::MAX);
    assert_eq!(table.len(), 0);
    assert_eq!(table.get(0), None);
    assert_eq!(table.lookup(Address::V4(0)), None);
    assert_eq!(table.lookup(Address::V6(u128::MAX)), None);

    let mut router: Router<u8, List<'_, Prefix>, 0> =
        Router::configure(List(&[]), &mut List(&[])).unwrap();
    assert!(!router.replace(&mut List(&[row])));
    assert!(router.replace(&mut List(&[])));
    assert_eq!(router.lookup(Address::V4(0)), None);
    assert!(Router::<u8, _, 0>::configure(List(&[]), &mut List(&[row])).is_none());
}

#[test]
fn removal_preserves_order_and_reopens_exactly_one_slot() {
    let rows = [
        forward(Address::V4(0), 0, 1),
        forward(Address::V4(0), 0, 2),
        forward(Address::V4(0), 0, 3),
        forward(Address::V4(0), 0, 4),
    ];
    for removed in [0, 1, 3, 4, usize::MAX] {
        let mut table: RouteTable<u8, 4> = RouteTable::new();
        for row in rows {
            assert!(table.insert(row));
        }
        assert!(!table.insert(rows[0]));
        for (index, row) in rows.iter().enumerate() {
            assert_eq!(table.get(index), Some(*row));
        }
        table.erase(removed);
        let mut at = 0;
        for (index, row) in rows.iter().enumerate() {
            if index != removed {
                assert_eq!(table.get(at), Some(*row));
                at += 1;
            }
        }
        assert_eq!(table.len(), at);
        assert_eq!(table.get(at), None);
        assert_eq!(table.insert(rows[0]), removed < rows.len());
        assert_eq!(table.len(), 4);
        assert!(!table.insert(rows[0]));
    }
}

#[test]
fn longest_ipv6_match_keeps_the_first_action_on_ties() {
    let address = 0x2001_0db8_0000_0000_0000_0000_0000_0001;
    let rows = [
        forward(Address::V4(0), 0, 1),
        forward(Address::V6(0), 0, 2),
        forward(Address::V6(address), 127, 3),
        Route {
            prefix: prefix(Address::V6(address), 128),
            action: Action::Discard,
        },
        forward(Address::V6(address), 128, 4),
    ];
    let mut table: RouteTable<u8, 5> = RouteTable::new();
    for row in rows {
        assert!(table.insert(row));
    }
    assert_eq!(table.lookup(Address::V6(address)), Some(rows[3]));
    assert_eq!(table.lookup(Address::V6(address - 1)), Some(rows[2]));
    assert_eq!(table.lookup(Address::V6(address + 1)), Some(rows[1]));
    assert_eq!(table.lookup(Address::V4(u32::MAX)), Some(rows[0]));
    table.erase(3);
    assert_eq!(table.lookup(Address::V6(address)), Some(rows[4]));
    assert!(Prefix::new(Address::V4(0), 33).is_none());
    assert!(Prefix::new(Address::V6(0), 129).is_none());
}

#[test]
fn two_more_specific_routes_cover_an_aggregate_without_a_discard_row() {
    let generated = [prefix(Address::V4(0xc0a8_4000), 19)];
    let rows = [
        forward(Address::V4(0xc0a8_4000), 20, 1),
        forward(Address::V4(0xc0a8_5000), 20, 2),
    ];
    let router: Router<u8, _, 2> = Router::configure(List(&generated), &mut List(&rows)).unwrap();
    for address in 0xc0a8_4000..=0xc0a8_5fff {
        let selected = usize::from(address >= 0xc0a8_5000);
        assert_eq!(router.lookup(Address::V4(address)), Some(rows[selected]));
    }
    assert_eq!(router.lookup(Address::V4(0xc0a8_3fff)), None);
    assert_eq!(router.lookup(Address::V4(0xc0a8_6000)), None);
}

#[test]
fn every_aggregate_remains_protected_after_route_replacement() {
    let generated = [
        prefix(Address::V4(0xc0a8_0000), 16),
        prefix(Address::V4(0xc0a8_4000), 19),
    ];
    let fallback = forward(Address::V4(0), 0, 1);
    let equal = forward(Address::V4(0xc0a8_4000), 19, 2);
    let specific = forward(Address::V4(0xc0a8_4100), 24, 3);
    let discard = Route {
        prefix: generated[1],
        action: Action::Discard,
    };
    let destination = Address::V4(0xc0a8_4101);
    let mut router: Router<u8, _, 3> =
        Router::configure(List(&generated), &mut List(&[fallback, equal, specific])).unwrap();
    assert_eq!(router.lookup(destination), Some(specific));
    assert!(!router.replace(&mut List(&[fallback, equal, discard, specific])));
    assert_eq!(router.lookup(destination), Some(specific));
    assert_eq!(router.lookup(Address::V4(0x0a00_0001)), Some(fallback));
    assert!(router.replace(&mut List(&[fallback, equal])));
    assert_eq!(router.lookup(destination), None);
    assert_eq!(router.lookup(Address::V4(0x0a00_0001)), Some(fallback));
    assert!(router.replace(&mut List(&[fallback, discard])));
    assert_eq!(router.lookup(destination), Some(discard));
    assert!(router.replace(&mut List(&[fallback])));
    assert_eq!(router.lookup(destination), None);
    assert!(router.replace(&mut List(&[])));
    assert_eq!(router.lookup(destination), None);
    assert_eq!(router.lookup(Address::V4(0x0a00_0001)), None);
}

#[test]
fn overflowing_configuration_stops_after_the_first_refused_row() {
    let rows = [forward(Address::V4(0), 0, 1); 5];
    let mut source = List(&rows);
    assert!(Router::<u8, _, 2>::configure(List(&[]), &mut source).is_none());
    assert_eq!(source.0.len(), 2);
}

#[test]
fn zero_send_form_is_independent_of_receive_recognition_and_source_permission() {
    let own = [0xc000_0201];
    for broadcasts in [&[][..], &[0][..]] {
        for zero_form_send in [false, true] {
            let host = Host4 {
                own: List(&own),
                broadcast: List(broadcasts),
                groups: List(&[]),
                zero_form_send,
            };
            assert_eq!(receive4(host, true, 0xc000_0202, 0), !broadcasts.is_empty());
            assert_eq!(
                may_send4(host, false, true, true, own[0], 0),
                zero_form_send
            );
            assert!(!may_send4(host, false, true, true, 0, 0xffff_ffff));
            assert!(may_send4(host, true, true, true, 0, 0xffff_ffff));
            assert!(receive4(host, true, 0, own[0]));
            assert!(!may_send4(host, true, true, true, own[0], 1));
            assert!(!may_send4(host, true, true, true, 0xe000_0001, 0xffff_ffff));
        }
    }
}
