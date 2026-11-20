use crate::Link;
use crate::draw::{Draw, Draws, Keyed};
use crate::types::*;
use alloc::{vec, vec::Vec};

pub(crate) type TestLink = Link<Vec<u8>, 65, 65, 65, 130, 3, 65, 16, 32, 8257, 65, 65, 125000>;
const LOCAL_MAC: Mac = [2, 0, 0, 0, 0, 1];
const PEER_MAC: Mac = [2, 0, 0, 0, 0, 2];
const LOCAL4: Ip4 = [192, 0, 2, 1];
const PEER4: Ip4 = [192, 0, 2, 2];
const PEER: Ip6 = [0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2];
const ROUTER: Ip6 = [0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9];

pub(crate) struct Zero;
impl Draws for Zero {
    fn sample(&mut self, _draw: Draw, _bound: u64) -> u64 {
        0
    }
}

pub(crate) fn config() -> Config {
    Config {
        ipv4: vec![LOCAL4],
        interface_id: crate::interface_identifier(LOCAL_MAC),
        work_capacity: 64,
        output_capacity: 40000,
        ..Config::default()
    }
}

pub(crate) fn run(f: fn()) {
    // Inline output Rows and whole-state admission clones exceed the default test stack.
    std::thread::Builder::new()
        .stack_size(512 * 1024 * 1024)
        .spawn(f)
        .expect("start test thread")
        .join()
        .expect("test thread succeeded");
}

#[test]
fn whole_frames() {
    run(crate::layer::whole_frame_examples);
}

fn start() -> TestLink {
    TestLink::new_with(config(), &mut Zero).expect("configured storage fits")
}
fn assigned() -> TestLink {
    let mut c = config();
    c.dup_addr_detect_transmits = 0;
    let mut s = TestLink::new_with(c, &mut Zero).expect("configured storage fits");
    s.out.clear();
    s
}
fn datagram(body: Vec<u8>) -> Datagram<Vec<u8>> {
    Datagram {
        head: [0; 72],
        head_len: 0,
        body,
    }
}
fn data6(s: &TestLink) -> Packet6<Vec<u8>> {
    Packet6 {
        source: s.own_link_local(),
        destination: PEER,
        content: Content::Data(datagram(vec![1, 2, 3])),
        next_hop: None,
    }
}
fn advertisement(router: bool, solicited: bool, override_: bool, mac: Option<Mac>) -> NdMessage {
    let mut m = NdMessage::new(NdBody::Na {
        router,
        solicited,
        override_,
        target: PEER,
    });
    if let Some(mac) = mac {
        assert!(m.options.push(NdOption::TargetLinkAddr(mac)).is_ok());
    }
    m
}
fn prefix() -> PrefixInfo {
    PrefixInfo {
        prefix_length: 64,
        on_link: true,
        autonomous: false,
        valid_lifetime: Lifetime::Seconds(60),
        preferred_lifetime: Lifetime::Seconds(30),
        prefix_addr: [0x20, 1, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    }
}
fn ra() -> NdMessage {
    NdMessage::new(NdBody::Ra {
        hop: None,
        managed: false,
        other: false,
        lifetime: 0,
        reachable: None,
        retrans: None,
    })
}
fn multicast_ip() -> IpFields {
    IpFields {
        src: ROUTER,
        dst: all_nodes(),
        hop_limit: 255,
    }
}

#[test]
fn initial_membership_and_dad_match_the_host_start() {
    run(initial_membership);
}
fn initial_membership() {
    let s = start();
    assert_eq!(s.now(), 0);
    assert_eq!(s.reachable_time, 15000);
    assert_eq!(s.rs_due, 0);
    assert_eq!(
        s.own_link_local(),
        [
            0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xfe, 0, 0, 1
        ]
    );
    assert!(!s.assigned(s.own_link_local()));
    assert_eq!(s.out.len(), 3);
    assert!(matches!(s.out.get(0),Some(Output::Listen(g)) if *g==all_nodes()));
    assert!(matches!(s.out.get(1),Some(Output::Join(g)) if *g==all_nodes()));
    assert!(
        matches!(s.out.get(2),Some(Output::Listen(g)) if *g==crate::solicited_node(s.own_link_local()))
    );
}

#[test]
fn arp_resolution_preserves_fields_and_releases_queued_data_before_reply() {
    run(arp_resolution);
}
fn arp_resolution() {
    let mut s = start();
    s.out.clear();
    let p = Packet4 {
        source: LOCAL4,
        destination: PEER4,
        datagram: datagram(vec![0x45, 0, 0, 20]),
    };
    assert!(s.step_with(Action::Send4(p), &mut Zero).is_none());
    assert_eq!(s.arp_pending.len(), 1);
    assert!(
        matches!(s.out.get(0),Some(Output::Arp(dst,p)) if *dst==[255;6] && p.op==1 && p.sha==LOCAL_MAC && p.spa==LOCAL4 && p.tpa==PEER4 && p.tha==[0;6])
    );
    let reply = ArpPacket {
        hrd: 1,
        pro: 0x0800,
        op: 2,
        sha: PEER_MAC,
        spa: PEER4,
        tha: LOCAL_MAC,
        tpa: LOCAL4,
    };
    assert!(s.step_with(Action::Arp(reply), &mut Zero).is_none());
    assert!(s.arp_pending.is_empty());
    assert_eq!(s.arp.len(), 1);
    assert!(
        matches!(s.out.get(1),Some(Output::Ipv4(mac,p)) if *mac==PEER_MAC && p.datagram.body==[0x45,0,0,20])
    );
    let request = ArpPacket { op: 1, ..reply };
    assert!(s.step_with(Action::Arp(request), &mut Zero).is_none());
    assert!(
        matches!(s.out.get(2),Some(Output::Arp(mac,p)) if *mac==PEER_MAC && p.op==2 && p.sha==LOCAL_MAC && p.spa==LOCAL4 && p.tha==PEER_MAC && p.tpa==PEER4)
    );
}

#[test]
fn arp_invalid_spaces_and_failure_preserve_cooldown() {
    run(arp_validation);
}
fn arp_validation() {
    let mut s = start();
    s.out.clear();
    let p = Packet4 {
        source: LOCAL4,
        destination: PEER4,
        datagram: datagram(vec![0x45]),
    };
    s.send4(p, &[LOCAL4]);
    assert_eq!(s.last_arp.len(), 1);
    let invalid = ArpPacket {
        hrd: 2,
        pro: 0x0800,
        op: 2,
        sha: PEER_MAC,
        spa: PEER4,
        tha: LOCAL_MAC,
        tpa: LOCAL4,
    };
    s.receive_arp(&invalid, &[LOCAL4]);
    assert!(s.arp.is_empty());
    assert_eq!(s.arp_pending.len(), 1);
    s.fail_arp(PEER4);
    assert!(s.arp_pending.is_empty());
    assert_eq!(s.last_arp.len(), 1);
    assert!(matches!(s.out.get(1), Some(Output::Unresolved4(_))));
    s.now = 999;
    assert!(!s.arp_allowed(PEER4));
    s.now = 1000;
    assert!(s.arp_allowed(PEER4));
    let mut c = config();
    c.ipv4.clear();
    let mut silent = TestLink::new_with(c, &mut Zero).expect("storage fits");
    silent.receive_arp(&ArpPacket { hrd: 1, ..invalid }, &[]);
    assert!(silent.arp.is_empty());
}

#[test]
fn neighbor_resolution_and_advertisement_flags_follow_nud() {
    run(neighbor_resolution);
}
fn neighbor_resolution() {
    let mut s = assigned();
    let p = data6(&s);
    s.send_to_hop(p, PEER);
    assert_eq!(s.neighbor(PEER).expect("pending").nud, Nud::Incomplete);
    s.confirm(PEER);
    assert_eq!(s.neighbor(PEER).expect("pending").nud, Nud::Incomplete);
    s.receive_na(&advertisement(false, true, true, Some(PEER_MAC)), &mut Zero);
    let n = s.neighbor(PEER).expect("resolved");
    assert_eq!(n.nud, Nud::Reachable);
    assert_eq!(n.due, 15000);
    assert!(n.queue.is_empty());
    assert!(matches!(s.out.get(1),Some(Output::Ipv6(mac,_)) if *mac==PEER_MAC));
    s.receive_na(
        &advertisement(false, false, true, Some(PEER_MAC)),
        &mut Zero,
    );
    assert_eq!(s.neighbor(PEER).expect("resolved").nud, Nud::Reachable);
    s.receive_na(
        &advertisement(false, true, false, Some(LOCAL_MAC)),
        &mut Zero,
    );
    let n = s.neighbor(PEER).expect("resolved");
    assert_eq!(n.nud, Nud::Stale);
    assert_eq!(n.mac, Some(PEER_MAC));
    s.now = 1000;
    s.receive_na(&advertisement(false, true, false, None), &mut Zero);
    let n = s.neighbor(PEER).expect("resolved");
    assert_eq!(n.nud, Nud::Reachable);
    assert_eq!(n.mac, Some(PEER_MAC));
    assert_eq!(n.due, 16000);
    assert_eq!(n.confirmed_at, 1000);
}

#[test]
fn stale_neighbors_probe_and_failed_resolution_returns_every_packet() {
    run(neighbor_timers);
}
fn neighbor_timers() {
    let mut s = assigned();
    s.learn(PEER, PEER_MAC, None);
    let p = data6(&s);
    s.send_to_hop(p, PEER);
    assert_eq!(s.neighbor(PEER).expect("neighbor").nud, Nud::Delay);
    s.now = 5000;
    s.service_neighbor(PEER);
    let n = s.neighbor(PEER).expect("neighbor");
    assert_eq!(n.nud, Nud::Probe);
    assert_eq!(n.probes, 1);
    assert_eq!(n.due, 6000);
    let mut failed = assigned();
    let first = data6(&failed);
    let mut second = first.clone();
    second.content = Content::Data(datagram(vec![4]));
    failed.send_to_hop(first, PEER);
    failed.send_to_hop(second, PEER);
    failed.now = 1000;
    failed.service_neighbor(PEER);
    failed.now = 2000;
    failed.service_neighbor(PEER);
    assert_eq!(failed.neighbor(PEER).expect("pending").probes, 3);
    failed.now = 2999;
    failed.service_neighbor(PEER);
    assert!(failed.neighbor(PEER).is_some());
    failed.now = 3000;
    failed.service_neighbor(PEER);
    assert!(failed.neighbor(PEER).is_none());
    assert!(matches!(
        failed.out.get(3),
        Some(Output::AddressUnreachable(_, 3))
    ));
    assert!(matches!(
        failed.out.get(4),
        Some(Output::AddressUnreachable(_, 3))
    ));
    assert_eq!(failed.last_ns.len(), 1);
}

#[test]
fn redirects_preserve_router_flags_and_require_the_current_first_hop() {
    run(redirects);
}
fn redirects() {
    let mut flag = false;
    loop {
        let mut s = assigned();
        s.learn(PEER, PEER_MAC, Some(flag));
        s.put_destination(Destination {
            address: PEER,
            next_hop: ROUTER,
            last_used: 0,
        });
        let ip = IpFields {
            src: ROUTER,
            dst: s.own_link_local(),
            hop_limit: 255,
        };
        let m = NdMessage::new(NdBody::Redirect {
            target: PEER,
            destination: PEER,
        });
        s.receive_redirect(&ip, &m, PEER, PEER, &mut Zero);
        assert_eq!(s.neighbor(PEER).expect("neighbor").is_router, flag);
        assert_eq!(s.current_hop(PEER), Some(PEER));
        let mut changed = m;
        assert!(
            changed
                .options
                .push(NdOption::TargetLinkAddr(LOCAL_MAC))
                .is_ok()
        );
        s.put_destination(Destination {
            address: PEER,
            next_hop: ROUTER,
            last_used: 0,
        });
        s.receive_redirect(&ip, &changed, PEER, PEER, &mut Zero);
        let n = s.neighbor(PEER).expect("neighbor");
        assert_eq!(n.is_router, flag);
        assert_eq!(n.mac, Some(LOCAL_MAC));
        assert_eq!(n.nud, Nud::Stale);
        s.receive_redirect(&ip, &changed, ROUTER, PEER, &mut Zero);
        assert_eq!(s.current_hop(PEER), Some(PEER));
        if flag {
            break;
        }
        flag = true;
    }
}

#[test]
fn expired_destinations_drop_nd_while_deprecated_addresses_receive() {
    run(address_reception);
}
fn address_reception() {
    let mut s = assigned();
    let local = s.make_address(prefix().prefix_addr);
    let mut a = LocalAddress::new(local);
    a.valid_until = Some(5);
    s.install_address(a, &mut Zero, false, false);
    s.now = 5;
    s.put_destination(Destination {
        address: PEER,
        next_hop: ROUTER,
        last_used: 0,
    });
    let ip = IpFields {
        src: ROUTER,
        dst: local,
        hop_limit: 255,
    };
    let m = NdMessage::new(NdBody::Redirect {
        target: PEER,
        destination: PEER,
    });
    s.receive_nd(&ip, &m, false, &mut Zero);
    assert_eq!(s.current_hop(PEER), Some(ROUTER));
    s.expire_address(local);
    assert!(s.local_address(local).is_none());
    s.receive_nd(&ip, &m, false, &mut Zero);
    assert_eq!(s.current_hop(PEER), Some(ROUTER));
    let mut s = assigned();
    let mut a = LocalAddress::new(local);
    a.preferred_until = Some(0);
    s.install_address(a, &mut Zero, false, false);
    assert_eq!(
        s.local_address(local).expect("local").status,
        AddressStatus::Deprecated
    );
    s.put_destination(Destination {
        address: PEER,
        next_hop: ROUTER,
        last_used: 0,
    });
    s.receive_nd(&ip, &m, false, &mut Zero);
    assert_eq!(s.current_hop(PEER), Some(PEER));
}

#[test]
fn dad_collision_never_assigns_and_disables_a_hardware_derived_link_local() {
    run(dad_collision);
}
fn dad_collision() {
    let mut s = start();
    let local = s.own_link_local();
    let ip = IpFields {
        src: unspecified(),
        dst: crate::solicited_node(local),
        hop_limit: 255,
    };
    let m = NdMessage::new(NdBody::Ns(local));
    s.receive_nd(&ip, &m, false, &mut Zero);
    assert!(s.addresses.is_empty());
    assert!(!s.ipv6_enabled);
    assert_eq!(s.out.len(), 6);
    assert!(matches!(s.out.get(3),Some(Output::Leave(g)) if *g==crate::solicited_node(local)));
    assert!(matches!(s.out.get(4),Some(Output::Duplicate(a)) if *a==local));
    assert!(matches!(s.out.get(5), Some(Output::Ipv6Disabled)));
    let mut s = start();
    let ip = IpFields {
        src: PEER,
        dst: local,
        hop_limit: 255,
    };
    s.receive_nd(
        &ip,
        &NdMessage::new(NdBody::Na {
            router: false,
            solicited: false,
            override_: true,
            target: local,
        }),
        false,
        &mut Zero,
    );
    assert!(s.ipv6_enabled);
    assert_eq!(s.addresses.len(), 1);
}

#[test]
fn dad_waits_for_the_complete_final_interval_and_membership_is_shared() {
    run(dad_and_membership);
}
fn dad_and_membership() {
    let mut s = start();
    let local = s.own_link_local();
    s.service_dad(local);
    assert_eq!(s.local_address(local).expect("tentative").dad_sent, 1);
    assert!(!s.assigned(local));
    s.now = 999;
    s.service_dad(local);
    assert!(!s.assigned(local));
    s.now = 1000;
    s.service_dad(local);
    assert!(s.assigned(local));
    let mut other = local;
    other[0] = 0x20;
    other[1] = 1;
    let mut a = LocalAddress::new(other);
    a.anycast = true;
    s.install_address(a, &mut Zero, false, false);
    let before = s.out.len();
    s.remove_address(local);
    assert_eq!(s.out.len(), before);
    assert!(s.local_address(other).expect("shared").joined);
    s.remove_address(other);
    assert_eq!(s.out.len(), before + 1);
    assert!(matches!(s.out.get(before), Some(Output::Leave(_))));
}

#[test]
fn on_link_lifetimes_are_independent_of_slaac_protection() {
    run(prefix_lifetimes);
}
fn prefix_lifetimes() {
    let mut s = assigned();
    let mut p = prefix();
    p.valid_lifetime = Lifetime::Seconds(61 * 86400);
    s.on_link_prefix(&p);
    p.valid_lifetime = Lifetime::Seconds(7 * 86400);
    s.on_link_prefix(&p);
    assert_eq!(
        s.prefixes.get(0).expect("prefix").expires,
        Some(7 * 86400 * 1000)
    );
    p.on_link = false;
    p.valid_lifetime = Lifetime::Seconds(0);
    s.on_link_prefix(&p);
    assert_eq!(s.prefixes.len(), 1);
    p.on_link = true;
    s.on_link_prefix(&p);
    assert!(s.prefixes.is_empty());
    p = prefix();
    p.autonomous = true;
    p.valid_lifetime = Lifetime::Seconds(10000);
    s.autonomous_prefix(&p, false, false, &mut Zero, false);
    let address = s.make_address(p.prefix_addr);
    p.valid_lifetime = Lifetime::Seconds(0);
    p.preferred_lifetime = Lifetime::Seconds(0);
    s.on_link_prefix(&p);
    s.autonomous_prefix(&p, false, false, &mut Zero, false);
    let a = s.local_address(address).expect("autoconfigured");
    assert_eq!(a.valid_until, Some(7200000));
    assert_eq!(a.status, AddressStatus::Deprecated);
    assert!(s.prefixes.is_empty());
}

#[test]
fn ra_duplicate_options_preserve_event_order_and_existing_slaac_updates() {
    run(ra_options);
}
fn ra_options() {
    let mut c = config();
    c.dup_addr_detect_transmits = 0;
    c.slaac_capacity = 1;
    let mut s = TestLink::new_with(c, &mut Zero).expect("storage fits");
    let link_local = s.own_link_local();
    s.remove_address(link_local);
    let mut manual = link_local;
    manual[15] = 7;
    s.install_address(LocalAddress::new(manual), &mut Zero, false, false);
    s.out.clear();
    let mut p = prefix();
    p.autonomous = true;
    p.preferred_lifetime = Lifetime::Seconds(0);
    let mut m = ra();
    assert!(m.options.push(NdOption::PrefixInfo(p)).is_ok());
    p.preferred_lifetime = Lifetime::Seconds(30);
    assert!(m.options.push(NdOption::PrefixInfo(p)).is_ok());
    assert!(
        s.step_with(Action::Nd(multicast_ip(), m, false), &mut Zero)
            .is_none()
    );
    let address = s.make_address(p.prefix_addr);
    assert_eq!(
        s.local_address(address).expect("slaac").status,
        AddressStatus::Preferred
    );
    assert_eq!(s.out.len(), 7);
    assert!(matches!(s.out.get(0), Some(Output::Listen(_))));
    assert!(matches!(s.out.get(1), Some(Output::Join(_))));
    assert!(matches!(s.out.get(2),Some(Output::Assigned(a)) if *a==address));
    assert!(matches!(s.out.get(3),Some(Output::Deprecated(a)) if *a==address));
    assert!(matches!(s.out.get(4),Some(Output::Preferred(a)) if *a==address));
    assert!(matches!(
        s.out.get(5),
        Some(Output::ConfigurationFlags(false, false))
    ));
    assert!(matches!(s.out.get(6), Some(Output::Parameters(..))));
    p.prefix_addr[7] = 1;
    s.autonomous_prefix(&p, false, false, &mut Zero, false);
    assert_eq!(s.addresses.len(), 2);
}

#[test]
fn refused_actions_leave_the_complete_state_unchanged() {
    run(capacity_refusal);
}
fn capacity_refusal() {
    let mut c = config();
    c.work_capacity = 11;
    let mut s = TestLink::new_with(c, &mut Zero).expect("storage fits");
    let local = s.own_link_local();
    let before = s.out.len();
    assert!(matches!(
        s.step_with(Action::Install(LocalAddress::new(PEER)), &mut Zero),
        Some(Output::Busy)
    ));
    assert_eq!(s.addresses.len(), 1);
    assert_eq!(s.out.len(), before);
    assert_eq!(s.now(), 0);
    assert!(!s.assigned(local));
    assert_eq!(s.work_reserve(), 11);
    let m = NdMessage::new(NdBody::Ns(local));
    let ip = IpFields {
        src: PEER,
        dst: local,
        hop_limit: 255,
    };
    assert!(s.step_with(Action::Nd(ip, m, false), &mut Zero).is_none());
    assert_eq!(s.out.len(), before);
    assert_eq!(s.addresses.len(), 1);
}

struct Counting {
    calls: u64,
}
impl Draws for Counting {
    fn sample(&mut self, _draw: Draw, bound: u64) -> u64 {
        self.calls += 1;
        self.calls.min(bound)
    }
}
#[test]
fn keyed_choices_answer_each_draw_number_and_bound_the_same_way() {
    let mut draws = Keyed::new([7; 32]);
    let fixed = draws.sample(Draw::Fixed(2), 1000);
    assert!(fixed <= 1000);
    assert_eq!(draws.sample(Draw::Fixed(2), 1000), fixed);
    assert_eq!(draws.sample(Draw::Address([0; 16], 2), 1000), fixed);
    assert!(draws.sample(Draw::Fixed(2), 3) <= 3);
    let mut high = [0; 16];
    high[0] = 255;
    let addressed = draws.sample(Draw::Address(high, 2), 1000);
    assert_eq!(draws.sample(Draw::Address(high, 2), 1000), addressed);
    assert_eq!(draws.sample(Draw::Fixed(0), 0), 0);
}

#[test]
fn router_cursor_preserves_every_supported_router_count_across_wrap() {
    assert_eq!(router_modulus(16), Some(720720));
    assert!(router_modulus(128).is_none());
    let mut small = RouterCursor::<3>::new();
    assert!(RouterCursor::<46>::fits());
    assert!(!RouterCursor::<47>::fits());
    assert!(!RouterCursor::<128>::fits());
    let mut large = RouterCursor::<46>::new();
    for step in 0..1000 {
        for count in 1..=3 {
            assert_eq!(small.remainder(count), step % count);
        }
        for count in 1..=46 {
            assert_eq!(large.remainder(count), step % count);
        }
        small.advance();
        large.advance();
    }
}

#[test]
fn constructors_reject_unrepresentable_cursors_and_action_storage_before_drawing() {
    run(reject_unrepresentable_storage);
}

fn reject_unrepresentable_storage() {
    type WideRouters = Link<Vec<u8>, 65, 65, 65, 130, 3, 65, 47, 32, 8257, 65, 65, 125000>;
    assert!(TestLink::fits(&config()));
    assert!(!WideRouters::fits(&config()));
    let mut draws = Counting { calls: 0 };
    assert!(WideRouters::new_with(config(), &mut draws).is_none());
    assert!(WideRouters::new(config()).is_none());
    assert_eq!(draws.calls, 0);
}

/// RFC 2464 section 4: the identifier of the RFC's example address, and
/// a configuration that claims a hardware-derived identifier with another
/// value is refused.
#[test]
fn hardware_derived_identifier_is_the_eui64_of_the_address() {
    run(derived_identifier);
}

fn derived_identifier() {
    assert_eq!(
        crate::interface_identifier([0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde]),
        [0x36, 0x56, 0x78, 0xff, 0xfe, 0x9a, 0xbc, 0xde]
    );
    let mut other = config();
    other.interface_id = [0x36, 0x56, 0x78, 0xff, 0xfe, 0x9a, 0xbc, 0xde];
    assert!(!TestLink::fits(&other));
    assert!(TestLink::new_with(other, &mut Zero).is_none());
    let mut supplied = config();
    supplied.interface_id = [0x36, 0x56, 0x78, 0xff, 0xfe, 0x9a, 0xbc, 0xde];
    supplied.hardware_derived_id = false;
    assert!(TestLink::fits(&supplied));
}

/// RFC 894 and RFC 2464 section 2: a datagram of the MTU is taken and a
/// longer one refused; an MTU option lowers the IPv6 limit.
#[test]
fn packets_longer_than_the_mtu_are_refused() {
    run(mtu_limits);
}

fn mtu_limits() {
    let mut s = assigned();
    let send4 = |s: &mut TestLink, length: usize| {
        s.out.clear();
        let packet = Packet4 {
            source: LOCAL4,
            destination: [255; 4],
            datagram: datagram(vec![0x45; length]),
        };
        assert!(s.step_with(Action::Send4(packet), &mut Zero).is_none());
    };
    send4(&mut s, 1500);
    assert!(matches!(s.out.get(0), Some(Output::Ipv4(..))));
    send4(&mut s, 1501);
    assert!(matches!(
        s.out.get(0),
        Some(Output::PacketTooLarge(false, 1501, 1500))
    ));
    let local = s.own_link_local();
    let send6 = |s: &mut TestLink, length: usize| {
        s.out.clear();
        let mut group = [0; 16];
        group[0] = 0xff;
        group[1] = 0x02;
        group[15] = 1;
        let packet = Packet6 {
            source: local,
            destination: group,
            content: Content::Data(datagram(vec![0x60; length])),
            next_hop: None,
        };
        assert!(s.step_with(Action::Send6(packet), &mut Zero).is_none());
    };
    send6(&mut s, 1500);
    assert!(matches!(s.out.get(0), Some(Output::Ipv6(..))));
    send6(&mut s, 1501);
    assert!(matches!(
        s.out.get(0),
        Some(Output::PacketTooLarge(true, 1501, 1500))
    ));
    s.link_mtu = 1280;
    send6(&mut s, 1280);
    assert!(matches!(s.out.get(0), Some(Output::Ipv6(..))));
    send6(&mut s, 1281);
    assert!(matches!(
        s.out.get(0),
        Some(Output::PacketTooLarge(true, 1281, 1280))
    ));
}

#[test]
fn admission_preserves_owned_ipv4_configuration_and_its_storage() {
    run(preserve_owned_ipv4_configuration);
}

fn preserve_owned_ipv4_configuration() {
    let mut c = config();
    c.work_capacity = 11;
    c.ipv4.push([198, 51, 100, 1]);
    let expected = c.ipv4.clone();
    let storage = c.ipv4.as_ptr();
    let mut link = TestLink::new_with(c, &mut Zero).expect("storage fits");
    let action = Action::Install(LocalAddress::new(PEER));
    assert_eq!(link.config.ipv4, expected);
    assert_eq!(link.config.ipv4.as_ptr(), storage);
    assert!(matches!(
        link.step_with(action, &mut Zero),
        Some(Output::Busy)
    ));
    assert_eq!(link.config.ipv4, expected);
    assert_eq!(link.config.ipv4.as_ptr(), storage);
    assert!(link.step_with(Action::Drain, &mut Zero).is_some());
    assert_eq!(link.config.ipv4, expected);
    assert_eq!(link.config.ipv4.as_ptr(), storage);
    assert!(link.step(Action::Drain).is_some());
    assert_eq!(link.config.ipv4, expected);
    assert_eq!(link.config.ipv4.as_ptr(), storage);
}

#[test]
fn output_pressure_refuses_ticks_without_moving_the_machine_clock() {
    run(output_pressure);
}

fn output_pressure() {
    use crate::{Command, Host, IpAddress, Next};
    use fictionet_core::{Down, FromIter, Room, SM, Time, Up};
    let mut s = assigned();
    for _ in 0..s.config.output_capacity {
        assert!(s.out.push(Output::Join(all_nodes())).is_ok());
    }
    assert!(matches!(
        s.step_with(Action::Tick, &mut Zero),
        Some(Output::Blocked)
    ));
    assert_eq!(s.now(), 0);
    assert_eq!(s.rs_sent, 0);
    assert_eq!(s.out.len(), 40000);
    let mut host = Host::new(s);
    assert!(!Room::<Up<Vec<u8>>>::room(&host));
    let request = Command::Send(Next {
        datagram: datagram(vec![0x45; 20]),
        next_hop: IpAddress::V4(PEER4),
    });
    let mut input = FromIter([Down(request)].into_iter());
    assert_eq!(SM::step(&mut host, Time(1), &mut input), Some(Time(1)));
    assert_eq!(host.link.now(), 0);
    assert!(fictionet_core::Source::next(&mut input).is_some());
}

#[test]
fn router_advertisements_preserve_unspecified_parameters_and_stop_soliciting() {
    run(ra_parameters);
}
fn ra_parameters() {
    let mut s = assigned();
    s.service_rs();
    assert_eq!(s.rs_sent, 1);
    s.out.clear();
    let mut message = NdMessage::new(NdBody::Ra {
        hop: Some(72),
        managed: true,
        other: false,
        lifetime: 100,
        reachable: Some(40000),
        retrans: Some(2000),
    });
    assert!(
        message
            .options
            .push(NdOption::SourceLinkAddr(PEER_MAC))
            .is_ok()
    );
    s.receive_ra(&multicast_ip(), &message, false, &mut Zero);
    assert!(s.rs_stopped);
    assert_eq!(s.routers.len(), 1);
    assert_eq!(s.reachable_time, 20000);
    let neighbor = s.neighbor(ROUTER).expect("router");
    assert!(neighbor.is_router);
    assert_eq!(neighbor.nud, Nud::Stale);
    let zero = NdMessage::new(NdBody::Ra {
        hop: Some(0),
        managed: false,
        other: true,
        lifetime: 0,
        reachable: Some(0),
        retrans: Some(0),
    });
    s.receive_ra(&multicast_ip(), &zero, false, &mut Zero);
    assert!(s.routers.is_empty());
    assert!(s.neighbor(ROUTER).expect("retained neighbor").is_router);
    assert_eq!(s.cur_hop_limit, 72);
    assert_eq!(s.base_reachable_time, 40000);
    assert_eq!(s.retrans_timer, 2000);
    let before = s.out.len();
    s.service_rs();
    assert_eq!(s.out.len(), before);
}

struct Announce;
impl Draws for Announce {
    fn sample(&mut self, draw: Draw, _bound: u64) -> u64 {
        match draw {
            Draw::Address(_, 4) => 1,
            Draw::Address(_, 5) => 3,
            _ => 0,
        }
    }
}
#[test]
fn unsolicited_announcements_keep_flags_clear_and_share_a_persistent_cooldown() {
    run(announcements);
}
fn announcements() {
    let mut s = assigned();
    let local = s.own_link_local();
    s.link_address_changed([2, 0, 0, 0, 0, 3], &mut Announce);
    s.service_announcement(local);
    assert_eq!(s.out.len(), 1);
    s.now = 999999;
    s.service_announcement(local);
    assert_eq!(s.out.len(), 1);
    s.now = 1000000;
    s.service_announcement(local);
    assert_eq!(s.out.len(), 2);
    s.link_address_changed([2, 0, 0, 0, 0, 4], &mut Announce);
    s.service_announcement(local);
    assert_eq!(s.out.len(), 2);
    s.now = 2000000;
    s.service_announcement(local);
    assert_eq!(s.out.len(), 3);
    let Some(Output::Ipv6(mac, packet)) = s.out.get(2) else {
        panic!("announcement");
    };
    assert_eq!(*mac, multicast_mac(all_nodes()));
    assert_eq!(packet.source, local);
    assert_eq!(packet.destination, all_nodes());
    let Content::Nd(message) = &packet.content else {
        panic!("discovery message");
    };
    assert!(
        matches!(message.body,NdBody::Na {router:false,solicited:false,override_:true,target} if target==local)
    );
    assert!(
        matches!(message.options.get(0),Some(NdOption::TargetLinkAddr(mac)) if mac==[2,0,0,0,0,4])
    );
}

#[test]
fn slaac_reuses_link_local_membership_without_repeating_group_events() {
    run(shared_ra_options);
}
fn shared_ra_options() {
    let mut s = assigned();
    let mut p = prefix();
    p.autonomous = true;
    p.preferred_lifetime = Lifetime::Seconds(0);
    let mut message = ra();
    assert!(message.options.push(NdOption::PrefixInfo(p)).is_ok());
    p.preferred_lifetime = Lifetime::Seconds(30);
    assert!(message.options.push(NdOption::PrefixInfo(p)).is_ok());
    let address = s.make_address(p.prefix_addr);
    assert_eq!(
        crate::solicited_node(address),
        crate::solicited_node(s.own_link_local())
    );
    assert!(
        s.step_with(Action::Nd(multicast_ip(), message, false), &mut Zero)
            .is_none()
    );
    assert_eq!(s.out.len(), 5);
    assert!(matches!(s.out.get(0),Some(Output::Assigned(a)) if *a==address));
    assert!(matches!(s.out.get(1),Some(Output::Deprecated(a)) if *a==address));
    assert!(matches!(s.out.get(2),Some(Output::Preferred(a)) if *a==address));
    assert!(matches!(
        s.out.get(3),
        Some(Output::ConfigurationFlags(false, false))
    ));
    assert!(matches!(s.out.get(4), Some(Output::Parameters(..))));
}
