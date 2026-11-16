use super::*;
use crate::FromIter;
use alloc::vec;
use alloc::vec::Vec;

type Small = Network<Vec<u8>, 4, 4, 4, 8>;

/// An IPv4 header from 10.0.0.1 to 10.0.0.2 with nothing after it.
fn sample() -> Vec<u8> {
    vec![
        69, 0, 0, 20, 0, 0, 0, 0, 64, 1, 0, 0, 10, 0, 0, 1, 10, 0, 0, 2,
    ]
}

/// The same header to another address.
fn to(last: u8) -> Vec<u8> {
    let mut packet = sample();
    packet[19] = last;
    packet
}

fn v4(a: u8, b: u8, c: u8, d: u8) -> Address {
    Address::V4(u32::from_be_bytes([a, b, c, d]))
}

fn prefix(address: Address, length: u8) -> Prefix {
    Prefix::new(address, length).unwrap()
}

/// Links of 5, 7 and 0 delay holding 2, 1 and 1; 10.0.0.2 on port 1 and
/// everything else on port 2, the gateway.
fn three() -> Config<4, 4, 4> {
    let mut config = Config::new();
    assert_eq!(config.attach(Link { delay: 5, holds: 2 }), Some(0));
    assert_eq!(config.attach(Link { delay: 7, holds: 1 }), Some(1));
    assert_eq!(config.attach(Link { delay: 0, holds: 1 }), Some(2));
    assert!(config.route(prefix(v4(0, 0, 0, 0), 0), 2));
    assert!(config.route(prefix(v4(10, 0, 0, 2), 32), 1));
    assert!(config.mark_gateway(2));
    config
}

fn send(net: &mut Small, now: u64, port: usize, packets: Vec<Vec<u8>>) -> (Option<Time>, usize) {
    let mut inputs = FromIter(packets.into_iter());
    let wake = net.at(port).step(Time(now), &mut inputs);
    (wake, inputs.0.len())
}

fn pull(net: &mut Small, port: usize) -> Option<Vec<u8>> {
    Source::<Vec<u8>>::next(net.at(port))
}

fn notes(net: &mut Small) -> Vec<(Vec<u8>, Reason)> {
    let mut found = Vec::new();
    while let Some(note) = Source::<Dropped<Vec<u8>>>::next(net) {
        found.push((note.packet, note.reason));
    }
    found
}

fn accounted(net: &Small) -> bool {
    let drops = net.drops();
    net.taken()
        == net.delivered()
            + drops.malformed
            + drops.unrouted
            + drops.full
            + drops.condition
            + net.held() as u64
}

#[test]
fn the_destination_is_read_from_the_outer_header_only() {
    assert_eq!(destination(&sample()), Some(v4(10, 0, 0, 2)));
    assert_eq!(destination(&[]), None);
    let mut no_version = sample();
    no_version[0] = 0;
    assert_eq!(destination(&no_version), None);
    let mut short_header = sample();
    short_header[0] = 68;
    assert_eq!(destination(&short_header), None);
    assert_eq!(destination(&sample()[..19]), None);
    let mut trailing = sample();
    trailing.push(0);
    assert_eq!(destination(&trailing), None);
    // A loose source route option names another address; the outer
    // destination stands.
    let source_route = vec![
        70, 0, 0, 28, 0, 0, 0, 0, 64, 1, 0, 0, 10, 0, 0, 1, 10, 0, 0, 2, 131, 4, 4, 255, 5, 1, 0, 0,
    ];
    assert_eq!(destination(&source_route), Some(v4(10, 0, 0, 2)));
    // An IPv6 routing header naming another address.
    let mut extension = vec![96, 0, 0, 0, 0, 8, 43, 64];
    extension.extend([0; 16]);
    extension.extend([0; 15]);
    extension.extend([2, 44, 0, 0, 1, 255, 255, 255, 255]);
    assert_eq!(destination(&extension), Some(Address::V6(2)));
    assert_eq!(destination(&extension[..39]), None);
}

#[test]
fn the_longest_prefix_wins_and_the_first_among_equals() {
    let config = three();
    assert_eq!(config.port_for(v4(10, 0, 0, 2)), Some(1));
    assert_eq!(config.port_for(v4(10, 0, 0, 3)), Some(2));
    assert_eq!(config.port_for(Address::V6(167_772_162)), None);
    let mut equal: Config<4, 4, 4> = Config::new();
    assert_eq!(equal.attach(Link { delay: 0, holds: 1 }), Some(0));
    assert_eq!(equal.attach(Link { delay: 0, holds: 1 }), Some(1));
    assert!(equal.route(prefix(v4(0, 0, 0, 0), 0), 1));
    assert!(equal.route(prefix(v4(0, 0, 0, 0), 0), 0));
    assert_eq!(equal.port_for(v4(0, 0, 0, 7)), Some(1));
}

#[test]
fn a_configuration_names_only_attached_ports() {
    let mut config: Config<2, 1, 1> = Config::new();
    assert!(Prefix::new(v4(10, 0, 0, 0), 33).is_none());
    assert!(!config.route(prefix(v4(10, 0, 0, 0), 8), 0));
    assert_eq!(config.attach(Link { delay: 0, holds: 1 }), Some(0));
    assert!(config.route(prefix(v4(10, 0, 0, 0), 8), 0));
    assert!(!config.route(prefix(v4(10, 0, 0, 0), 8), 0));
    assert!(!config.mark_gateway(1));
    let window = Window {
        from: 0,
        to: 0,
        start: Time(5),
        stop: Some(Time(5)),
        effect: Condition::Drop,
    };
    assert!(!config.add_window(window));
    assert!(config.add_window(Window {
        stop: Some(Time(6)),
        ..window
    }));
    assert_eq!(config.attach(Link { delay: 0, holds: 1 }), Some(1));
    assert_eq!(config.attach(Link { delay: 0, holds: 1 }), None);
}

#[test]
fn a_packet_is_due_after_both_links_and_never_early() {
    let mut net: Small = Network::new(three());
    assert_eq!(send(&mut net, 0, 0, vec![sample()]), (Some(Time(12)), 0));
    assert_eq!(pull(&mut net, 1), None);
    assert_eq!(send(&mut net, 11, 0, vec![]), (Some(Time(12)), 0));
    assert_eq!(pull(&mut net, 1), None);
    assert_eq!(send(&mut net, 12, 0, vec![]), (Some(Time(12)), 0));
    assert_eq!(pull(&mut net, 2), None);
    assert_eq!(pull(&mut net, 1), Some(sample()));
    assert_eq!(pull(&mut net, 1), None);
    assert_eq!(net.delivered(), 1);
    assert!(accounted(&net));
}

#[test]
fn a_full_link_drops_and_a_pull_frees_its_place() {
    let mut net: Small = Network::new(three());
    send(&mut net, 0, 0, vec![sample(), sample()]);
    assert_eq!(notes(&mut net), vec![(sample(), Reason::Full)]);
    assert_eq!(net.held(), 1);
    send(&mut net, 12, 0, vec![]);
    assert_eq!(pull(&mut net, 1), Some(sample()));
    send(&mut net, 12, 0, vec![sample()]);
    assert_eq!(net.held(), 1);
    assert_eq!(net.drops().full, 1);
    assert!(accounted(&net));
}

#[test]
fn drops_are_counted_by_reason_in_the_order_taken() {
    let mut config = three();
    assert!(config.add_window(Window {
        from: 0,
        to: 2,
        start: Time(0),
        stop: None,
        effect: Condition::Drop,
    }));
    let mut net: Small = Network::new(config);
    let mut v6 = vec![96, 0, 0, 0, 0, 0, 59, 64];
    v6.extend([0; 32]);
    let packets = vec![vec![1, 2, 3], v6.clone(), to(9), sample()];
    send(&mut net, 0, 0, packets);
    assert_eq!(
        notes(&mut net),
        vec![
            (vec![1, 2, 3], Reason::Malformed),
            (v6, Reason::Unrouted),
            (to(9), Reason::Condition),
        ]
    );
    let drops = net.drops();
    assert_eq!(
        (drops.malformed, drops.unrouted, drops.full, drops.condition),
        (1, 1, 0, 1)
    );
    assert_eq!(net.taken(), 4);
    assert_eq!(net.held(), 1);
    assert!(accounted(&net));
}

#[test]
fn a_port_with_no_link_sends_and_gets_nothing() {
    let mut net: Small = Network::new(three());
    assert_eq!(send(&mut net, 0, 3, vec![sample()]), (None, 1));
    assert_eq!(pull(&mut net, 3), None);
    assert_eq!(net.taken(), 0);
}

#[test]
fn the_earliest_due_comes_first_then_the_first_taken() {
    let mut config: Config<4, 4, 4> = Config::new();
    assert_eq!(config.attach(Link { delay: 9, holds: 4 }), Some(0));
    assert_eq!(config.attach(Link { delay: 0, holds: 4 }), Some(1));
    assert_eq!(config.attach(Link { delay: 1, holds: 4 }), Some(2));
    assert!(config.route(prefix(v4(10, 0, 0, 0), 24), 1));
    let mut net: Small = Network::new(config);
    send(&mut net, 0, 0, vec![to(1)]);
    send(&mut net, 0, 2, vec![to(2), to(3)]);
    send(&mut net, 8, 2, vec![to(4)]);
    // Due at 9, 1, 1 and 9.
    send(&mut net, 9, 1, vec![]);
    assert_eq!(pull(&mut net, 1), Some(to(2)));
    assert_eq!(pull(&mut net, 1), Some(to(3)));
    assert_eq!(pull(&mut net, 1), Some(to(1)));
    assert_eq!(pull(&mut net, 1), Some(to(4)));
    assert_eq!(pull(&mut net, 1), None);
}

#[test]
fn a_held_packet_wakes_the_network_and_is_released_on_its_route() {
    let mut config = three();
    assert!(config.add_window(Window {
        from: 0,
        to: 1,
        start: Time(0),
        stop: Some(Time(20)),
        effect: Condition::Hold,
    }));
    let mut net: Small = Network::new(config);
    assert_eq!(send(&mut net, 0, 0, vec![sample()]), (Some(Time(20)), 0));
    assert_eq!(send(&mut net, 15, 0, vec![]), (Some(Time(20)), 0));
    assert_eq!(pull(&mut net, 1), None);
    assert_eq!(send(&mut net, 20, 0, vec![]), (Some(Time(20)), 0));
    assert_eq!(pull(&mut net, 1), Some(sample()));
    assert_eq!(send(&mut net, 30, 0, vec![]), (None, 0));
}

#[test]
fn an_open_window_adds_its_delay() {
    let mut config = three();
    assert!(config.add_window(Window {
        from: 0,
        to: 1,
        start: Time(0),
        stop: None,
        effect: Condition::Open(100),
    }));
    let mut net: Small = Network::new(config);
    assert_eq!(send(&mut net, 0, 0, vec![sample()]), (Some(Time(112)), 0));
}

#[test]
fn an_overdue_packet_asks_for_a_step_now() {
    let mut net: Small = Network::new(three());
    send(&mut net, 0, 0, vec![sample()]);
    assert_eq!(send(&mut net, 30, 0, vec![]), (Some(Time(30)), 0));
    // An earlier time does not move the clock back.
    assert_eq!(send(&mut net, 3, 0, vec![]), (Some(Time(30)), 0));
    assert_eq!(net.now(), Time(30));
}

#[test]
fn with_every_slot_in_use_the_rest_stay_with_the_host() {
    let mut config: Config<4, 4, 4> = Config::new();
    assert_eq!(config.attach(Link { delay: 0, holds: 8 }), Some(0));
    let mut net: Small = Network::new(config);
    let packets = (0..10).map(|_| vec![1]).collect();
    assert_eq!(send(&mut net, 0, 0, packets).1, 2);
    assert_eq!(notes(&mut net).len(), 8);
    assert_eq!(send(&mut net, 0, 0, vec![vec![1]]).1, 0);
    assert!(accounted(&net));
}
