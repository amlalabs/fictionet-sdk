//! The native run beside the step law of `StackAccept.ProgramOf` for the calls on the interface:
//! what each of them leaves of the receive limit, of `any_ip` and of the clock, read back by public
//! calls alone.

use fictionet_core::{Address, DadSource, Ipv4IdKey, NdSource, PortSource};
use fictionet_layer_ip::given::{GivenCidr, GivenRoute};
use fictionet_stack::device::{Device, DeviceCapabilities, Medium};
use fictionet_stack::iface::InterfaceOf;
use fictionet_stack::time::{Duration, Instant};

/// A device that brings nothing and takes what it is given.
struct Wire {
    medium: Medium,
    frame: Vec<u8>,
}

impl Device for Wire {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: 1514,
            loopback: false,
        }
    }
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        None
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {}
}

type Iface = InterfaceOf<
    { fictionet_stack::reassembly_arena(1500) },
    { fictionet_stack::message_arena(1500) },
>;

fn iface(medium: Medium, address: Option<[u8; 6]>) -> Iface {
    let mut wire = Wire {
        medium,
        frame: Vec::new(),
    };
    Iface::new(
        address,
        fictionet_layer_link::Sources {
            nd: NdSource::new([1; 32]),
            dad: DadSource::new([2; 32]),
        },
        PortSource::new([3; 32]),
        Ipv4IdKey::new([4; 32]),
        &mut wire,
        Instant::from_millis(7),
    )
    .expect("the MTU fits")
}

/// What the ledger holds of the interface: the receive limit, `any_ip` and the clock.
const fn held(iface: &Iface) -> (usize, bool, i64) {
    (
        iface.stack().receive_limit(),
        iface.stack().any_ip(),
        iface.now().total_micros(),
    )
}

fn each(medium: Medium, address: Option<[u8; 6]>) {
    let mut iface = iface(medium, address);
    let start = held(&iface);
    assert_eq!(
        start.2, 7000,
        "the clock is the time the interface was made at"
    );

    let cidr = GivenCidr {
        address: Address::V4([10, 0, 0, 1]),
        prefix_len: 24,
    };
    for answer in [iface.set_ip_addrs(&[cidr]), iface.set_ip_addrs(&[cidr; 9])] {
        assert_eq!(held(&iface), start, "set_ip_addrs answered {answer}");
    }
    let route = GivenRoute {
        cidr: GivenCidr {
            address: Address::V4([0, 0, 0, 0]),
            prefix_len: 0,
        },
        via_router: Address::V4([10, 0, 0, 254]),
        preferred_until: None,
        expires_at: None,
    };
    for answer in [iface.set_routes(&[route]), iface.set_routes(&[route; 9])] {
        assert_eq!(held(&iface), start, "set_routes answered {answer}");
    }
    for group in [0xE000_0001_u32, 0xE000_00FB, 0x0A00_0001] {
        let joined = iface.stack_mut().join_group4(group);
        assert_eq!(held(&iface), start, "join_group4 answered {joined}");
        let left = iface.stack_mut().leave_group4(group);
        assert_eq!(held(&iface), start, "leave_group4 answered {left}");
    }
    for group in [0xFF02_0000_0000_0000_0000_0000_0000_00FB_u128, 1] {
        let joined = iface.stack_mut().join_group6(group);
        assert_eq!(held(&iface), start, "join_group6 answered {joined}");
        let left = iface.stack_mut().leave_group6(group);
        assert_eq!(held(&iface), start, "leave_group6 answered {left}");
    }
    for timeout in [Duration::from_secs(30), Duration::from_micros(0)] {
        let taken = iface.stack_mut().set_reassembly_timeout(timeout);
        assert_eq!(
            held(&iface),
            start,
            "set_reassembly_timeout answered {taken}"
        );
    }
    for asked in [
        Some([2, 0, 0, 0, 0, 9]),
        Some([0; 6]),
        Some([1, 0, 0, 0, 0, 0]),
        None,
    ] {
        let taken = iface.stack_mut().set_hardware_addr(asked);
        assert_eq!(held(&iface), start, "set_hardware_addr answered {taken}");
    }
    let _ = iface.context().draw_port();
    assert_eq!(held(&iface), start, "draw_port");
    let _ = iface
        .stack()
        .udp_max_sizes(Address::V4([10, 0, 0, 1]), Address::V4([10, 0, 0, 2]), 0);
    assert_eq!(held(&iface), start, "udp_max_sizes");

    for limit in [0, 60, usize::MAX] {
        iface.stack_mut().set_receive_limit(limit);
        assert_eq!(held(&iface), (limit, start.1, start.2), "set_receive_limit");
    }
    for on in [true, false, true] {
        iface.stack_mut().set_any_ip(on);
        assert_eq!(held(&iface), (usize::MAX, on, start.2), "set_any_ip");
    }
}

#[test]
fn the_interface_calls_keep_the_limit_any_ip_and_the_clock_on_ethernet() {
    each(Medium::Ethernet, Some([2, 0, 0, 0, 0, 1]));
}

#[test]
fn the_interface_calls_keep_the_limit_any_ip_and_the_clock_on_bare_ip() {
    each(Medium::Ip, None);
}

/// What the ledger holds of what the program gave: the addresses, the routes, and whether a group
/// is joined. `set_routes` that answers true sets the routes read back and nothing else of these;
/// one that answers false, `draw_port` and `set_receive_limit` leave all of them.
#[test]
fn set_routes_draw_port_and_the_receive_limit_keep_what_was_given() {
    let mut iface = iface(Medium::Ethernet, Some([2, 0, 0, 0, 0, 1]));
    let cidr = GivenCidr {
        address: Address::V4([10, 0, 0, 1]),
        prefix_len: 24,
    };
    assert!(iface.set_ip_addrs(&[cidr]));
    assert!(iface.stack_mut().join_group4(0xE000_00FB));
    let route = GivenRoute {
        cidr: GivenCidr {
            address: Address::V4([0, 0, 0, 0]),
            prefix_len: 0,
        },
        via_router: Address::V4([10, 0, 0, 254]),
        preferred_until: None,
        expires_at: None,
    };
    assert!(iface.routes().is_empty());
    assert!(iface.set_routes(&[route]));
    assert!(one_route(iface.routes(), &route));
    assert_eq!(iface.ip_addrs(), [cidr]);
    assert!(iface.stack().has_group4(0xE000_00FB));
    assert!(!iface.set_routes(&[route; 9]));
    assert!(one_route(iface.routes(), &route));
    assert_eq!(iface.ip_addrs(), [cidr]);
    let _ = iface.context().draw_port();
    iface.stack_mut().set_receive_limit(60);
    assert!(one_route(iface.routes(), &route));
    assert_eq!(iface.ip_addrs(), [cidr]);
    assert!(iface.stack().has_group4(0xE000_00FB));
    assert!(!iface.stack().has_group4(0xE000_0001));
}

/// Whether `held` is the one route `route`.
fn one_route(held: &[GivenRoute], route: &GivenRoute) -> bool {
    held.len() == 1
        && held[0].cidr == route.cidr
        && held[0].via_router == route.via_router
        && held[0].preferred_until.is_none()
        && held[0].expires_at.is_none()
}
