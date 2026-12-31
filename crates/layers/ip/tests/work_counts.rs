//! Native storage callback counts for two sizes of empty IP arenas.
//!
//! This measures callbacks rather than total execution work. Each callback
//! contributes one step to a counted run; initialization fills also have a
//! cost proportional to the length of the storage they fill.
#![allow(missing_docs)]

use std::cell::Cell;
use std::rc::Rc;

use fictionet_layer_ip::{
    Arenas, Cidr4, Cidr6, Config, FREE, Ip, Limits, Memory, Message, NO_CIDR4, NO_CIDR6,
    NO_MESSAGE, NO_PMTU4, NO_PMTU6, NO_ROUTE4, NO_ROUTE6, PathMtu4, Pmtu6, Route4, Route6, Slot,
    layout,
};

/// The storage callbacks of one layer's arenas, shared by its arenas.
type Calls = Rc<Cell<usize>>;

fn hit(calls: &Calls) {
    calls.set(calls.get() + 1);
}

fn counted<T>(calls: &Calls, f: impl FnOnce() -> T) -> (T, usize) {
    calls.set(0);
    let result = f();
    (result, calls.get())
}

struct Counted<T>(Vec<T>, Calls);

fn counted_arena<T>(calls: &Calls, values: Vec<T>) -> Counted<T> {
    Counted(values, Rc::clone(calls))
}

impl<T> AsRef<[T]> for Counted<T> {
    fn as_ref(&self) -> &[T] {
        hit(&self.1);
        &self.0
    }
}

impl<T> AsMut<[T]> for Counted<T> {
    fn as_mut(&mut self) -> &mut [T] {
        hit(&self.1);
        &mut self.0
    }
}

struct Counting;

impl Memory for Counting {
    type Addresses4 = Counted<Cidr4>;
    type Addresses6 = Counted<Cidr6>;
    type Routes4 = Counted<Route4>;
    type Routes6 = Counted<Route6>;
    type Slots = Counted<Slot>;
    type Reassembly = Counted<u8>;
    type Messages = Counted<Message>;
    type MessageBytes = Counted<u8>;
    type PathMtu4 = Counted<PathMtu4>;
    type PathMtu6 = Counted<Pmtu6>;
}

const SIZES: [usize; 2] = [4, 8];

const fn limits(n: usize) -> Limits {
    Limits {
        addresses4: n,
        addresses6: n,
        routes4: n,
        routes6: n,
        slots: n,
        messages: 2 * n,
        path_mtu_entries: (n, n),
        ..Limits::new(1504)
    }
}

fn arenas(calls: &Calls, limits: &Limits) -> Arenas<Counting> {
    let need = layout(limits);
    Arenas {
        addresses4: counted_arena(calls, vec![NO_CIDR4; need.addresses4]),
        addresses6: counted_arena(calls, vec![NO_CIDR6; need.addresses6]),
        routes4: counted_arena(calls, vec![NO_ROUTE4; need.routes4]),
        routes6: counted_arena(calls, vec![NO_ROUTE6; need.routes6]),
        slots: counted_arena(calls, vec![FREE; need.slots]),
        reassembly: counted_arena(calls, vec![0; need.reassembly_bytes]),
        messages: counted_arena(calls, vec![NO_MESSAGE; need.messages]),
        message_bytes: counted_arena(calls, vec![0; need.messages_bytes]),
        path_mtu4: counted_arena(calls, vec![NO_PMTU4; need.path_mtu_entries.0]),
        path_mtu6: counted_arena(calls, vec![NO_PMTU6; need.path_mtu_entries.1]),
    }
}

fn layer(calls: &Calls, n: usize) -> Ip<Counting> {
    let limits = limits(n);
    Ip::new(Config::new(1500), &limits, arenas(calls, &limits)).expect("the arenas fit")
}

#[test]
fn arena_fit_reads_each_arena_once() {
    let tally = Calls::default();
    for n in SIZES {
        let limits = limits(n);
        let arenas = arenas(&tally, &limits);
        let (fits, calls) = counted(&tally, || arenas.fit(&layout(&limits)));
        assert!(fits);
        assert_eq!(calls, 10, "one read per arena at size {n}");
    }
}

#[test]
fn initialization_callbacks_follow_slot_count() {
    let tally = Calls::default();
    for n in SIZES {
        let limits = limits(n);
        let arenas = arenas(&tally, &limits);
        let (ip, calls) = counted(&tally, || Ip::new(Config::new(1500), &limits, arenas));
        assert!(ip.is_some());
        // Ten arena checks, one message table write, eight host callbacks,
        // one slot table write, and one byte-arena callback per slot.
        assert_eq!(calls, 20 + n, "initialization at size {n}");
    }
}

#[test]
fn configuration_refresh_takes_no_storage_callback() {
    let tally = Calls::default();
    for n in SIZES {
        let mut ip = layer(&tally, n);
        let ((), calls) = counted(&tally, || ip.configured());
        assert_eq!(calls, 0, "configuration refresh at size {n}");
    }
}

#[test]
fn empty_slot_scan_reads_each_slot_once() {
    let tally = Calls::default();
    for n in SIZES {
        let mut ip = layer(&tally, n);
        let ((), calls) = counted(&tally, || ip.expire(0));
        assert_eq!(calls, n, "one read per empty slot at size {n}");
    }
}

#[test]
fn configured_payload_queries_use_cached_limits() {
    let tally = Calls::default();
    for n in SIZES {
        let ip = layer(&tally, n);
        let ((receive, send), calls) = counted(&tally, || ip.max_sizes4(0, (0, 0xc000_0201, 0)));
        let expected_receive = u32::try_from(layout(&limits(n)).data_max)
            .expect("configured receive size fits u32")
            .max(1480);
        assert_eq!((receive, send), (expected_receive, 1480));
        assert_eq!(calls, 0);
        let ((receive, send), calls) = counted(&tally, || {
            ip.max_sizes6(0x2001_0db8_0000_0000_0000_0000_0000_0001)
        });
        assert!(receive >= send);
        assert_eq!(send, 1460);
        assert_eq!(calls, 0);
    }
}

#[test]
fn configured_table_views_read_once() {
    let tally = Calls::default();
    for n in SIZES {
        let ip = layer(&tally, n);
        assert_eq!(counted(&tally, || ip.host.mtu6()), (1500, 0));
        assert_eq!(counted(&tally, || ip.host.addresses4().len()), (0, 1));
        assert_eq!(counted(&tally, || ip.host.addresses6().len()), (0, 1));
        assert_eq!(counted(&tally, || ip.host.routes4().len()), (0, 1));
        assert_eq!(counted(&tally, || ip.host.routes6().len()), (0, 1));
        assert_eq!(counted(&tally, || ip.host.pmtu6_entries().len()), (n, 1));
    }
}

#[test]
fn acquiring_configuration_does_not_access_storage() {
    let tally = Calls::default();
    for n in SIZES {
        let mut ip = layer(&tally, n);
        assert_eq!(counted(&tally, || ip.set_acquiring4(true)), ((), 0));
        assert_eq!(counted(&tally, || ip.set_acquiring4(false)), ((), 0));
    }
}

#[test]
fn configured_route_and_clock_updates_do_not_access_storage() {
    use fictionet_interface_packets::LinkParameters;

    let tally = Calls::default();
    for n in SIZES {
        let mut ip = layer(&tally, n);
        assert_eq!(counted(&tally, || ip.host.clear_routes4()), ((), 0));
        assert_eq!(counted(&tally, || ip.host.clear_routes6()), ((), 0));
        assert_eq!(counted(&tally, || ip.host.set_now(10)), ((), 0));
        assert_eq!(counted(&tally, || ip.host.tick(20)), (20, 0));
        assert_eq!(counted(&tally, || ip.host.path_mtu_clock(30)), ((), 0));
        assert_eq!(
            counted(&tally, || ip.host.link_parameters(LinkParameters {
                link_mtu: 1400,
                cur_hop_limit: 64,
                router: 0,
            })),
            ((), 0)
        );
        assert_eq!(counted(&tally, || ip.host.mtu6()), (1400, 0));
    }
}

#[test]
fn configured_address_and_route_installation_at_two_sizes() {
    let addr4 = Cidr4 {
        address: 0xc000_0201,
        prefix: 24,
    };
    let addr6 = Cidr6 {
        address: 0x2001_0db8_0000_0000_0000_0000_0000_0001,
        prefix: 64,
    };
    let route4 = Route4 {
        prefix: 0xc633_6400,
        prefix_len: 24,
        gateway: 0xc000_0202,
        expires_at: u64::MAX,
    };
    let route6 = Route6 {
        prefix: 0x2001_0db8_0001_0000_0000_0000_0000_0000,
        prefix_len: 64,
        gateway: 0x2001_0db8_0000_0000_0000_0000_0000_0002,
        expires_at: u64::MAX,
    };
    let tally = Calls::default();
    for n in SIZES {
        let mut ip = layer(&tally, n);
        assert_eq!(counted(&tally, || ip.host.add4(addr4)), (true, 1));
        assert_eq!(counted(&tally, || ip.host.add6(addr6)), (true, 1));
        assert_eq!(counted(&tally, || ip.host.add_route4(0, route4)), (true, 1));
        assert_eq!(counted(&tally, || ip.host.add_route6(0, route6)), (true, 1));
        assert_eq!(
            counted(&tally, || ip.host.addresses4() == [addr4]),
            (true, 1)
        );
        assert_eq!(
            counted(&tally, || ip.host.addresses6() == [addr6]),
            (true, 1)
        );
        assert_eq!(counted(&tally, || ip.host.routes4() == [route4]), (true, 1));
        assert_eq!(counted(&tally, || ip.host.routes6() == [route6]), (true, 1));
        assert_eq!(counted(&tally, || ip.host.holds4(addr4.address)), (true, 1));
        assert_eq!(counted(&tally, || ip.host.holds6(addr6.address)), (true, 1));
    }
}

#[test]
fn configured_group_membership_at_two_sizes() {
    let group4 = 0xef01_0203;
    let group6 = 0xff02_0000_0000_0000_0000_0000_0000_1234;
    let tally = Calls::default();
    for n in SIZES {
        let mut ip = layer(&tally, n);
        assert_eq!(counted(&tally, || ip.host.join_group4(group4)), (true, 0));
        assert_eq!(counted(&tally, || ip.host.join_group6(group6)), (true, 0));
        assert_eq!(counted(&tally, || ip.host.has_group4(group4)), (true, 0));
        assert_eq!(counted(&tally, || ip.host.has_group6(group6)), (true, 0));
        assert_eq!(counted(&tally, || ip.host.leave_group4(group4)), (true, 0));
        assert_eq!(counted(&tally, || ip.host.leave_group6(group6)), (true, 0));
        assert_eq!(counted(&tally, || ip.host.has_group4(group4)), (false, 0));
        assert_eq!(counted(&tally, || ip.host.has_group6(group6)), (false, 0));
    }
}
