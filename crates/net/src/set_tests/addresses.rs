//! The interface's addresses, routes and hardware address are kept below
//! `net`: IP keeps the lists it was given and chooses the routing from
//! them.

use fictionet_core::{Address, Cidr};

use super::rows::{Port, net};
use crate::Route;
use crate::address::Ipv4Address;
use crate::time::Instant;

#[test]
fn the_stack_keeps_the_addresses_net_was_given() {
    let mut p = Port::default();
    let mut n = net(&mut p, 1, [1; 32], 1, 0);
    let (iface, _) = n.split();
    let given = iface.core().ip_addrs();
    assert_eq!(given, [Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()]);
}

#[test]
fn ip_chooses_the_gateway_and_the_expiry_of_the_routes() {
    let mut p = Port::default();
    let mut n = net(&mut p, 1, [1; 32], 1, 0);
    let expiring = Route {
        cidr: Cidr::new(Address::V4([172, 16, 0, 0]), 12).unwrap(),
        expires_at: Some(Instant::from_micros(2_500)),
        ..Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 8))
    };
    let held = Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 1));
    let gateway = Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 9));
    n.set_routes(&[expiring, held, gateway]).unwrap();
    assert_eq!(&n.routes()[..], &[expiring, held, gateway][..]);
    let (iface, _) = n.split();
    assert_eq!(iface.core().routes().len(), 3);
    // Two default routes stand in the table in the order given, also the one
    // through the host's own address.
    let routing = iface.core().addressing().routing;
    assert_eq!(routing.gateway4, 0);
    assert_eq!(routing.routes4_len, 3);
    let via = |at: usize| routing.routes4[at].gateway.to_be_bytes();
    assert_eq!(via(0), [10, 0, 0, 8]);
    assert_eq!(via(1), [10, 0, 0, 1]);
    assert_eq!(via(2), [10, 0, 0, 9]);
    assert_eq!(
        routing.routes4[0].expires_at, 3,
        "2500 us is kept through its millisecond"
    );
    assert_eq!(routing.routes4[1].expires_at, u64::MAX);
    // The only default route is the default gateway.
    n.set_routes(&[expiring, gateway]).unwrap();
    let (iface, _) = n.split();
    let routing = iface.core().addressing().routing;
    assert_eq!(routing.gateway4, u32::from_be_bytes([10, 0, 0, 9]));
    assert_eq!(routing.routes4_len, 1);
}
