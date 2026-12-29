//! What a port and a router refuse to be made of.

use super::*;

#[test]
fn a_port_is_refused_what_no_router_may_hold() {
    let with = |hardware, addresses: &[Cidr]| {
        let wire = Wire::new(Medium::Ethernet, 1500);
        Port::new(wire, hardware, link_secrets(0), addresses).err()
    };
    let good = hardware(Medium::Ethernet, 0);
    let group = HardwareAddress::Ethernet(EthernetAddress([1, 0, 0, 0, 0, 1]));
    assert_eq!(with(good, &[]), None);
    assert_eq!(with(group, &[]), Some(Error::HardwareAddress));
    assert_eq!(with(HardwareAddress::Ip, &[]), Some(Error::HardwareAddress));
    for bad in [[0; 4], [127, 0, 0, 1], [224, 0, 0, 1], [10, 0, 0, 255]] {
        assert_eq!(with(good, &[cidr(v4(bad), 24)]), Some(Error::Address));
    }
    assert_eq!(
        with(good, &[cidr(v6(0xff02 << 112 | 1), 64)]),
        Some(Error::Address)
    );
    let five: Vec<_> = (1..6).map(|n| cidr(v4([10, 0, 0, n]), 24)).collect();
    assert_eq!(with(good, &five), Some(Error::Address));

    let small = Wire::new(Medium::Ip, 67);
    let made = Port::new(small, HardwareAddress::Ip, link_secrets(0), &[]);
    assert_eq!(made.err(), Some(Error::Device));
    if let Ok(over) = usize::try_from(u64::from(u32::MAX) + 69) {
        let huge_ip = Wire::new(Medium::Ip, over);
        let made = Port::new(huge_ip, HardwareAddress::Ip, link_secrets(0), &[]);
        assert_eq!(made.err(), Some(Error::Device));
        let huge_eth = Wire::new(Medium::Ethernet, over);
        let made = Port::new(huge_eth, good, link_secrets(0), &[]);
        assert_eq!(made.err(), Some(Error::Device));
    }
    let narrow = Wire::new(Medium::Ip, 1279);
    let made = Port::new(
        narrow,
        HardwareAddress::Ip,
        link_secrets(0),
        &[cidr(v6(A6), 64)],
    );
    assert_eq!(made.err(), Some(Error::Address));
}

#[test]
fn a_router_is_refused_ports_and_slots_that_do_not_fit() {
    let wire = Wire::new(Medium::Ip, 1500);
    let error_of = |routes, slots: Vec<Slot<1500>>| {
        Router::builder(vec![port(wire.clone(), 0)], slots)
            .routes(routes)
            .build()
            .err()
    };
    let two = || vec![Slot::EMPTY; 2];
    let past = route(1, cidr(v4([0; 4]), 0), v4(A));
    let mixed = route(0, cidr(v4([0; 4]), 0), v6(A6));
    let nowhere = route(0, cidr(v4([0; 4]), 0), v4([0; 4]));
    assert_eq!(error_of(vec![], two()), None);
    assert_eq!(error_of(vec![past], two()), Some(Error::NoPort));
    assert_eq!(error_of(vec![mixed], two()), Some(Error::Address));
    assert_eq!(error_of(vec![nowhere], two()), Some(Error::Address));
    assert_eq!(error_of(vec![], vec![Slot::EMPTY]), Some(Error::Slots));
    let large = port(Wire::new(Medium::Ip, 1501), 0);
    let made = Router::builder(vec![large.clone()], two()).build();
    assert_eq!(made.err(), Some(Error::Slots));

    let mut r = rig(&[IP], vec![]);
    assert_eq!(r.router.set_port(0, large), Err(Error::Slots));
    assert_eq!(r.router.set_port(1, Port::UNUSED), Err(Error::NoPort));
    assert_eq!(r.router.set_ip_addrs(1, &[]), Err(Error::NoPort));
    assert_eq!(r.router.set_routes(vec![past]), Err(Error::NoPort));
    assert_eq!(r.router.counts(1), None);
}

#[test]
fn a_router_runs_on_arrays_and_slices() {
    let ports = [0, 1].map(|at| port(Wire::new(Medium::Ip, 1500), at));
    let mut slots = [const { Slot::<1500>::EMPTY }; 2];
    let mut router = Router::builder(ports, &mut slots[..]).build().unwrap();
    let p = packet4(A, B, 100, 0, 64);
    router.device_mut(0).unwrap().received.push_back(p.clone());
    router.poll(at_ms(0));
    assert_eq!(router.device_mut(1).unwrap().sent, [one_hop_on(&p)]);
}

#[test]
fn without_a_rule_every_packet_passes() {
    let ports = [0, 1].map(|at| port(Wire::new(Medium::Ip, 1500), at));
    let slots = [Slot::<1500>::EMPTY; 2];
    let mut router = Router::builder(ports, slots).build().unwrap();
    let mut passes = |from: usize, p: Vec<u8>| {
        let expected = one_hop_on(&p);
        router.device_mut(from).unwrap().received.push_back(p);
        router.poll(at_ms(0));
        let out = &mut router.device_mut(1 - from).unwrap().sent;
        assert_eq!(std::mem::take(out), [expected]);
    };
    for protocol in 0..=u8::MAX {
        for (from, a, b) in [(0, A, B), (1, B, A)] {
            let mut p = packet4(a, b, 60, 0, 64);
            p[9] = protocol;
            seal(&mut p);
            passes(from, p);
        }
        // An IPv6 header that starts with the hop-by-hop options must have them.
        if protocol != 0 {
            for (from, a, b) in [(0, A6, B6), (1, B6, A6)] {
                let mut p = packet6(a, b, 100, 64);
                p[6] = protocol;
                passes(from, p);
            }
        }
    }
}

/// Two types of device: one that receives one packet and takes none, and a wire.
enum Either {
    Once(Option<Vec<u8>>),
    Wire(Wire),
}

impl Device for Either {
    fn capabilities(&self) -> DeviceCapabilities {
        match self {
            Self::Once(_) => Wire::new(Medium::Ip, 1500).capabilities(),
            Self::Wire(wire) => wire.capabilities(),
        }
    }

    fn receive(&mut self, now: Instant) -> Option<&[u8]> {
        match self {
            Self::Once(packet) => packet.as_deref(),
            Self::Wire(wire) => wire.receive(now),
        }
    }

    fn release(&mut self) {
        match self {
            Self::Once(packet) => *packet = None,
            Self::Wire(wire) => wire.release(),
        }
    }

    fn transmit(&mut self, now: Instant, len: usize) -> Option<&mut [u8]> {
        match self {
            Self::Once(_) => None,
            Self::Wire(wire) => wire.transmit(now, len),
        }
    }

    fn send(&mut self) {
        if let Self::Wire(wire) = self {
            wire.send();
        }
    }
}

#[test]
fn ports_have_devices_of_different_types_in_an_enum() {
    let p = packet4(A, B, 60, 0, 9);
    let wire = Wire::new(Medium::Ip, 1500);
    let mut nets = 0..;
    let ports = [Either::Once(Some(p.clone())), Either::Wire(wire)].map(|device| {
        let net = nets.next().unwrap();
        let own = cidr(v4([10, 0, net, 1]), 24);
        Port::new(device, HardwareAddress::Ip, link_secrets(net), &[own]).unwrap()
    });
    let mut router = Router::builder(ports, [Slot::<1500>::EMPTY; 2])
        .build()
        .unwrap();
    router.poll(at_ms(0));
    assert!(matches!(router.device_mut(0), Some(Either::Once(None))));
    let Some(Either::Wire(wire)) = router.device_mut(1) else {
        panic!("the second port has the wire");
    };
    assert_eq!(wire.sent, [one_hop_on(&p)]);
}
