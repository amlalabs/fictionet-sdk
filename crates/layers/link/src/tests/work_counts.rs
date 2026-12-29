//! Native storage callback counts for ordinary address-table operations at
//! two configured sizes. Each callback contributes one counted step.

use std::cell::Cell;
use std::rc::Rc;

use fictionet_core::{DadSource, NdSource};
use fictionet_interface_packets::{
    Address4Request, AddressReport, AddressRequest, Confirm, LinkAnswer, LinkCall,
};
use fictionet_layer_link::nd::{
    Dest6, NO_DEST6, NO_NEIGHBOUR6, NO_OWN, NO_ROUTER6, Neighbour6, Own, Router6,
};
use fictionet_layer_link::{
    Arenas, Config, Link, Medium, Memory, NO_NEIGHBOUR, NOTHING_OWED, NOTHING_UP, Neighbour, Owed,
    OwedUp, Sources, layout,
};

/// The reads and writes of every table of one link, shared by its tables.
#[derive(Default)]
struct Tally {
    reads: Cell<usize>,
    writes: Cell<usize>,
}

fn count<T>(tally: &Tally, f: impl FnOnce() -> T) -> (T, usize, usize) {
    tally.reads.set(0);
    tally.writes.set(0);
    let value = f();
    (value, tally.reads.get(), tally.writes.get())
}

struct Table<T>(Vec<T>, Rc<Tally>);

fn table<T>(tally: &Rc<Tally>, values: Vec<T>) -> Table<T> {
    Table(values, Rc::clone(tally))
}

impl<T> AsRef<[T]> for Table<T> {
    fn as_ref(&self) -> &[T] {
        self.1.reads.set(self.1.reads.get() + 1);
        &self.0
    }
}

impl<T> AsMut<[T]> for Table<T> {
    fn as_mut(&mut self) -> &mut [T] {
        self.1.writes.set(self.1.writes.get() + 1);
        &mut self.0
    }
}

struct Counting;

impl crate::memory::closed::Closed for Counting {}

impl Memory for Counting {
    type Addresses = Table<u32>;
    type Neighbours = Table<Neighbour>;
    type Own = Table<Own>;
    type Neighbours6 = Table<Neighbour6>;
    type Routers6 = Table<Router6>;
    type Destinations6 = Table<Dest6>;
    type Owed = Table<Owed>;
    type OwedUp = Table<OwedUp>;
}

fn make_link(tally: &Rc<Tally>, size: usize) -> Link<Counting> {
    let config = Config {
        addresses: size,
        neighbours: size,
        ..Config::DEFAULT
    };
    make_link_with_config(tally, &config)
}

fn make_link_with_config(tally: &Rc<Tally>, config: &Config) -> Link<Counting> {
    let need = layout(config);
    let arenas = Arenas {
        addresses: table(tally, vec![0; need.addresses]),
        broadcasts: table(tally, vec![0; need.addresses]),
        neighbours: table(tally, vec![NO_NEIGHBOUR; need.neighbours]),
        own: table(tally, vec![NO_OWN; need.addresses6]),
        neighbours6: table(tally, vec![NO_NEIGHBOUR6; need.neighbours6]),
        routers6: table(tally, vec![NO_ROUTER6; need.routers6]),
        destinations6: table(tally, vec![NO_DEST6; need.destinations6]),
        owed: table(tally, vec![NOTHING_OWED; need.owed]),
        owed_up: table(tally, vec![NOTHING_UP; need.owed_up]),
    };
    Link::new(
        config,
        arenas,
        Medium::Ip,
        [2, 0, 0, 0, 0, 1],
        Sources {
            nd: NdSource::new([1; 32]),
            dad: DadSource::new([2; 32]),
        },
        1500,
    )
    .expect("the configured arenas fit")
}

#[test]
fn address_table_work_at_two_sizes() {
    let tally = Rc::new(Tally::default());
    for size in [4, 12] {
        let (mut link, reads, writes) = count(&tally, || make_link(&tally, size));
        assert_eq!((reads, writes), (9, 6));
        let addresses: Vec<_> = (1..=u32::try_from(size).expect("small table"))
            .map(|i| 0xc000_0200 + i)
            .collect();
        assert_eq!(
            count(&tally, || link.set_addresses(&addresses)),
            (size, 0, 1)
        );
        let address = *addresses.last().expect("nonempty table");
        assert_eq!(count(&tally, || link.ours(address)), (true, 1, 0));
        assert_eq!(count(&tally, || link.place4(address)), (size - 1, 1, 0));
        assert_eq!(count(&tally, || link.neighbours_len()), (size, 1, 0));
        assert_eq!(count(&tally, || link.first_empty()), (0, 1, 0));
        assert_eq!(count(&tally, || link.advance(1)), ((), 0, 0));
        assert_eq!(count(&tally, || link.set_receive_limit(1400)), ((), 0, 0));
    }
}

#[test]
fn configured_broadcast_table_work_at_two_sizes() {
    let tally = Rc::new(Tally::default());
    for size in [4, 12] {
        let mut link = make_link(&tally, size);
        let addresses: Vec<_> = (0..u32::try_from(size).expect("small table"))
            .map(|i| 0x0a00_0001 + (i << 8))
            .collect();
        let broadcasts: Vec<_> = addresses.iter().map(|address| address | 255).collect();
        assert_eq!(link.set_addresses(&addresses), size);
        assert_eq!(
            count(&tally, || link.set_ipv4_broadcasts(&broadcasts)),
            ((), size + 3, 1)
        );
    }
}

#[test]
fn configured_address_requests_at_two_sizes() {
    let tally = Rc::new(Tally::default());
    for size in [4, 12] {
        let mut link = make_link(&tally, size);
        let first = 0xc000_0201;
        let second = 0xc000_0202;

        assert_eq!(
            count(&tally, || link.address4(Address4Request::Install(first))),
            ((), size + 3, 1)
        );
        assert_eq!(
            count(&tally, || link.address4(Address4Request::Install(first))),
            ((), 1, 1)
        );
        assert_eq!(
            count(&tally, || link.address4(Address4Request::Install(second))),
            ((), size + 3, 1)
        );
        assert_eq!(
            count(&tally, || link.address4(Address4Request::Withdraw(first))),
            ((), size + 4, 1)
        );
        assert!(!link.ours(first));
        assert!(link.ours(second));
        assert_eq!(
            count(&tally, || link.address4(Address4Request::Withdraw(second))),
            ((), 3, 1)
        );
        assert!(!link.ours(second));
    }
}

#[test]
fn configured_ipv6_queries_at_two_sizes() {
    let tally = Rc::new(Tally::default());
    for size in [4, 12] {
        let config = Config {
            addresses6: size,
            neighbours6: size,
            routers6: size,
            ..Config::DEFAULT
        };
        let mut link = make_link_with_config(&tally, &config);
        let address = 0x2001_0db8_0000_0000_0000_0000_0000_0001;

        assert_eq!(count(&tally, || link.nd.routers_len()), (size, 1, 0));
        assert_eq!(count(&tally, || link.nd.any_router()), (0, 1, 0));
        assert_eq!(
            count(&tally, || link.nd.reachable_router()),
            (0, 3 * size + 1, 0)
        );
        assert_eq!(
            count(&tally, || link.nd.default_router()),
            (0, 3 * size + 2, 0)
        );
        assert_eq!(count(&tally, || link.report(address)), (None, 1, 0));

        link.request(
            0,
            AddressRequest::Install {
                address,
                anycast: false,
                preferred_lifetime: None,
                valid_lifetime: None,
            },
        );
        assert_eq!(
            count(&tally, || link.report(address)),
            (Some(AddressReport::Assigned(address)), 2, 0)
        );
        link.request(0, AddressRequest::Withdraw(address));
        assert_eq!(count(&tally, || link.report(address)), (None, 1, 0));
    }
}

#[test]
fn configured_control_calls_at_two_sizes() {
    let tally = Rc::new(Tally::default());
    for size in [4, 12] {
        let config = Config {
            addresses: size,
            neighbours: size,
            addresses6: size,
            neighbours6: size,
            routers6: size,
            ..Config::DEFAULT
        };
        let mut link = make_link_with_config(&tally, &config);
        let v4 = 0xc000_0201;
        let v6 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;

        assert_eq!(
            count(&tally, || link
                .call(0, LinkCall::Address4(Address4Request::Install(v4)))),
            (LinkAnswer::Done, size + 3, 1)
        );
        assert_eq!(
            count(&tally, || link
                .call(0, LinkCall::Address4(Address4Request::Withdraw(v4)))),
            (LinkAnswer::Done, 3, 1)
        );
        assert_eq!(
            count(&tally, || link.call(
                0,
                LinkCall::Address(AddressRequest::Install {
                    address: v6,
                    anycast: false,
                    preferred_lifetime: None,
                    valid_lifetime: None,
                })
            )),
            (LinkAnswer::Done, 5, 2)
        );
        assert_eq!(
            count(&tally, || link.call(0, LinkCall::Report(v6))),
            (LinkAnswer::Reported(AddressReport::Assigned(v6)), 2, 0)
        );
        assert_eq!(
            count(&tally, || link
                .call(0, LinkCall::Confirm(Confirm { neighbor: v6 }))),
            (LinkAnswer::Done, 4, 0)
        );
        // The parameters name the default router (RFC 4861 section
        // 6.3.6), found by reading the Default Router List.
        let parameters = link.parameters();
        assert_eq!(
            count(&tally, || link.call(0, LinkCall::Parameters)),
            (LinkAnswer::Parameters(parameters), 3 * size + 2, 0)
        );
        assert_eq!(
            count(&tally, || link
                .call(0, LinkCall::Address(AddressRequest::Withdraw(v6)))),
            (LinkAnswer::Done, 5, 1)
        );
        assert_eq!(
            count(&tally, || link.call(0, LinkCall::Report(v6))),
            (LinkAnswer::Unreported, 1, 0)
        );
    }
}

#[test]
fn idle_public_views_and_release_at_two_sizes() {
    use fictionet_core::layer::{Holds, Layer, Takes};

    let tally = Rc::new(Tally::default());
    for size in [4, 12] {
        let mut link = make_link(&tally, size);
        let (wake, reads, writes) = count(&tally, || link.wake());
        assert_eq!((reads, writes), (0, 0));
        let (held, reads, writes) = count(&tally, || Takes::held(&link));
        assert!(held.is_none());
        assert_eq!((reads, writes), (0, 0));
        assert_eq!(count(&tally, || link.release(0, None)), ((), 0, 0));
        assert_eq!(count(&tally, || link.unblocked()), ((), 0, 0));
        assert_eq!(count(&tally, || link.wake()), (wake, 0, 0));
    }
}

#[test]
fn configured_bare_header_at_two_sizes() {
    use fictionet_core::Address;
    use fictionet_core::layer::{Layer, Sending};
    use fictionet_interface_packets::Frame;

    let request = Frame {
        next_hop: Address::v4(0xc000_0201),
        bytes: 64,
        tos: 0,
    };
    let tally = Rc::new(Tally::default());
    for size in [4, 12] {
        let mut link = make_link(&tally, size);
        let (result, reads, writes) = count(&tally, || link.header(&request));
        let Sending::Now(header) = result else {
            panic!("a configured bare link can carry the datagram");
        };
        // The bare medium adds neither a header nor a minimum frame length.
        assert_eq!((header.len, header.least), (0, 0));
        assert_eq!((reads, writes), (0, 0));
    }
}

#[test]
fn configured_bare_wrap_preserves_the_unit_at_two_sizes() {
    use fictionet_core::Address;
    use fictionet_core::layer::Layer;
    use fictionet_interface_packets::Frame;

    let request = Frame {
        next_hop: Address::v4(0xc000_0201),
        bytes: 64,
        tos: 0,
    };
    let tally = Rc::new(Tally::default());
    for size in [4, 12] {
        let mut link = make_link(&tally, size);
        assert_eq!(count(&tally, || link.want(0, &request)), ((), 0, 0));
        let mut unit = [7; 64];
        assert_eq!(
            count(&tally, || link.wrap(0, &request, &mut unit)),
            ((), 0, 0)
        );
        assert_eq!(unit, [7; 64]);
    }
}
