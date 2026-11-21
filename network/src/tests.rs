use super::*;
use alloc::vec;
use alloc::vec::Vec;
use fictionet_core::{Address, FromIter, Prefix};

type Small = Network<Vec<u8>>;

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
fn three() -> Config {
    let mut config = Config::new();
    assert_eq!(config.attach(Link { delay: 5, holds: 2 }), 0);
    assert_eq!(config.attach(Link { delay: 7, holds: 1 }), 1);
    assert_eq!(config.attach(Link { delay: 0, holds: 1 }), 2);
    assert!(config.route(prefix(v4(0, 0, 0, 0), 0), 2));
    assert!(config.route(prefix(v4(10, 0, 0, 2), 32), 1));
    assert!(config.mark_gateway(2));
    config
}

fn network(config: Config) -> Small {
    Network::new(config)
}

/// What one step gives: whether the port took the packets, the wake, the
/// packets left with the host, and the step's drop notes.
struct Stepped {
    accepted: bool,
    wake: Option<u128>,
    left: usize,
    notes: Vec<(Vec<u8>, Reason)>,
}

fn send(net: &mut Small, now: u64, port: usize, packets: Vec<Vec<u8>>) -> Stepped {
    let mut inputs = FromIter(packets.into_iter());
    let mut notes = Vec::new();
    let (accepted, wake) = net
        .at(port)
        .step(Time(now), &mut inputs, &mut |note: Dropped<Vec<u8>>| {
            notes.push((note.packet, note.reason));
        });
    Stepped {
        accepted,
        wake,
        left: inputs.0.len(),
        notes,
    }
}

fn wake(net: &mut Small, now: u64) -> Option<u128> {
    send(net, now, 0, vec![]).wake
}

fn pull(net: &mut Small, port: usize) -> Option<Vec<u8>> {
    net.at(port).next().map(|delivery| delivery.packet)
}

fn accounted(net: &Small) -> bool {
    let drops = net.drops();
    net.taken()
        == net.delivered()
            + drops.malformed
            + drops.unrouted
            + drops.full
            + drops.condition
            + net.held()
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
    let mut equal: Config = Config::new();
    assert_eq!(equal.attach(Link { delay: 0, holds: 1 }), 0);
    assert_eq!(equal.attach(Link { delay: 0, holds: 1 }), 1);
    assert!(equal.route(prefix(v4(0, 0, 0, 0), 0), 1));
    assert!(equal.route(prefix(v4(0, 0, 0, 0), 0), 0));
    assert_eq!(equal.port_for(v4(0, 0, 0, 7)), Some(1));
}

#[test]
fn a_configuration_names_only_attached_ports() {
    let mut config = Config::new();
    assert!(Prefix::new(v4(10, 0, 0, 0), 33).is_none());
    assert!(!config.route(prefix(v4(10, 0, 0, 0), 8), 0));
    assert_eq!(config.attach(Link { delay: 0, holds: 1 }), 0);
    assert!(config.route(prefix(v4(10, 0, 0, 0), 8), 0));
    assert!(!config.mark_gateway(1));
    let window = Window {
        from: 0,
        to: 0,
        start: Time(5),
        stop: Some(Time(5)),
        effect: Condition::Drop,
    };
    assert!(!config.add_window(window));
    assert!(!config.add_window(Window { to: 1, ..window }));
    assert!(config.add_window(Window {
        stop: Some(Time(6)),
        ..window
    }));
    assert_eq!(config.attach(Link { delay: 0, holds: 1 }), 1);
    assert!(config.mark_gateway(1));
}

#[test]
fn a_gateway_marked_twice_is_one_gateway() {
    let mut config = Config::new();
    assert_eq!(config.attach(Link { delay: 0, holds: 1 }), 0);
    assert_eq!(config.attach(Link { delay: 0, holds: 1 }), 1);
    assert!(config.mark_gateway(0));
    assert!(config.mark_gateway(0));
    assert!(config.is_gateway(0));
    assert!(!config.is_gateway(1));
    assert!(!config.is_gateway(2));
}

#[test]
fn a_configuration_of_any_size_makes_a_network() {
    let mut config = Config::new();
    let ports = 300;
    for _ in 0..ports {
        config.attach(Link {
            delay: 0,
            holds: usize::MAX,
        });
    }
    for last in 0..=255u8 {
        assert!(config.route(prefix(v4(10, 0, 0, last), 32), last as usize));
    }
    for port in 0..ports {
        assert!(config.add_window(Window {
            from: port,
            to: (port + 1) % ports,
            start: Time(1),
            stop: None,
            effect: Condition::Drop,
        }));
    }
    let mut net = network(config);
    let stepped = send(&mut net, 0, 299, vec![sample(), sample(), to(77)]);
    assert_eq!(stepped.notes, [] as [(Vec<u8>, Reason); 0]);
    assert_eq!(net.held(), 3);
    assert_eq!(pull(&mut net, 2), Some(sample()));
    assert_eq!(pull(&mut net, 2), Some(sample()));
    assert_eq!(pull(&mut net, 77), Some(to(77)));
    assert!(accounted(&net));
}

#[test]
fn a_full_count_refuses_what_it_cannot_take() {
    let mut net = network(three());
    net.taken = u64::MAX - 1;
    let stepped = send(&mut net, 0, 0, vec![sample(), to(9), to(8)]);
    assert!(stepped.accepted);
    assert_eq!(stepped.notes, [] as [(Vec<u8>, Reason); 0]);
    assert_eq!(stepped.left, 2);
    assert_eq!(net.taken(), u64::MAX);
    assert_eq!(net.held(), 1);
    let stepped = send(&mut net, 12, 0, vec![to(9)]);
    assert_eq!((stepped.accepted, stepped.left), (true, 1));
    // Pulls go on: a full count stops only what the network takes.
    assert_eq!(pull(&mut net, 1), Some(sample()));
    assert_eq!(net.held(), 0);
}

#[test]
fn a_packet_is_due_after_both_links_and_never_early() {
    let mut net = network(three());
    let first = send(&mut net, 0, 0, vec![sample()]);
    assert!(first.accepted);
    assert_eq!(first.wake, Some(12));
    assert_eq!(pull(&mut net, 1), None);
    assert_eq!(wake(&mut net, 11), Some(12));
    assert_eq!(pull(&mut net, 1), None);
    assert_eq!(wake(&mut net, 12), Some(12));
    assert_eq!(pull(&mut net, 2), None);
    assert_eq!(pull(&mut net, 1), Some(sample()));
    assert_eq!(pull(&mut net, 1), None);
    assert_eq!(net.delivered(), 1);
    assert!(accounted(&net));
}

#[test]
fn a_full_link_drops_and_a_pull_frees_its_place() {
    let mut net = network(three());
    let stepped = send(&mut net, 0, 0, vec![sample(), sample()]);
    assert_eq!(stepped.notes, vec![(sample(), Reason::Full)]);
    assert_eq!(net.held(), 1);
    send(&mut net, 12, 0, vec![]);
    assert_eq!(pull(&mut net, 1), Some(sample()));
    assert_eq!(
        send(&mut net, 12, 0, vec![sample()]).notes,
        [] as [(Vec<u8>, Reason); 0]
    );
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
    let mut net = network(config);
    let mut v6 = vec![96, 0, 0, 0, 0, 0, 59, 64];
    v6.extend([0; 32]);
    let packets = vec![vec![1, 2, 3], v6.clone(), to(9), sample()];
    let stepped = send(&mut net, 0, 0, packets);
    assert_eq!(
        stepped.notes,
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
    let mut net = network(three());
    let stepped = send(&mut net, 0, 3, vec![sample()]);
    assert!(!stepped.accepted);
    assert_eq!((stepped.wake, stepped.left), (None, 1));
    assert_eq!(pull(&mut net, 3), None);
    assert_eq!(net.taken(), 0);
}

#[test]
fn the_earliest_due_comes_first_then_the_first_taken() {
    let mut config: Config = Config::new();
    assert_eq!(config.attach(Link { delay: 9, holds: 1 }), 0);
    assert_eq!(config.attach(Link { delay: 0, holds: 6 }), 1);
    assert_eq!(config.attach(Link { delay: 1, holds: 1 }), 2);
    assert!(config.route(prefix(v4(10, 0, 0, 0), 24), 1));
    let mut net = network(config);
    send(&mut net, 0, 0, vec![to(1)]);
    send(&mut net, 0, 2, vec![to(2), to(3)]);
    send(&mut net, 4, 2, vec![to(5)]);
    send(&mut net, 8, 2, vec![to(4)]);
    send(&mut net, 0, 0, vec![to(6)]);
    // Due at 9, 1, 1, 5, 9 and 17.
    assert_eq!(wake(&mut net, 9), Some(9));
    assert_eq!(pull(&mut net, 1), Some(to(2)));
    assert_eq!(pull(&mut net, 1), Some(to(3)));
    assert_eq!(pull(&mut net, 1), Some(to(5)));
    assert_eq!(pull(&mut net, 1), Some(to(1)));
    assert_eq!(pull(&mut net, 1), Some(to(4)));
    assert_eq!(pull(&mut net, 1), None);
    assert_eq!(wake(&mut net, 9), Some(17));
    assert_eq!(wake(&mut net, 17), Some(17));
    assert_eq!(pull(&mut net, 1), Some(to(6)));
    assert!(accounted(&net));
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
    let mut net = network(config);
    assert_eq!(send(&mut net, 0, 0, vec![sample()]).wake, Some(20));
    assert_eq!(wake(&mut net, 15), Some(20));
    assert_eq!(pull(&mut net, 1), None);
    assert_eq!(wake(&mut net, 20), Some(20));
    assert_eq!(
        net.at(1).next(),
        Some(Delivery {
            source: 0,
            ordinal: 0,
            packet: sample()
        })
    );
    assert_eq!(wake(&mut net, 30), None);
}

#[test]
fn a_window_that_drops_held_packets_notes_them_in_the_order_taken() {
    let mut config: Config = Config::new();
    assert_eq!(config.attach(Link { delay: 0, holds: 2 }), 0);
    assert_eq!(config.attach(Link { delay: 0, holds: 2 }), 1);
    assert_eq!(config.attach(Link { delay: 0, holds: 2 }), 2);
    assert!(config.route(prefix(v4(10, 0, 0, 2), 32), 1));
    assert!(config.route(prefix(v4(10, 0, 0, 3), 32), 2));
    for to in [1, 2] {
        assert!(config.add_window(Window {
            from: 0,
            to,
            start: Time(0),
            stop: Some(Time(10)),
            effect: Condition::Hold,
        }));
        assert!(config.add_window(Window {
            from: 0,
            to,
            start: Time(10),
            stop: None,
            effect: Condition::Drop,
        }));
    }
    let mut net = network(config);
    assert_eq!(
        send(&mut net, 0, 0, vec![to(3), to(2)]).notes,
        [] as [(Vec<u8>, Reason); 0]
    );
    assert_eq!(
        send(&mut net, 5, 0, vec![to(2)]).notes,
        [] as [(Vec<u8>, Reason); 0]
    );
    assert_eq!(net.held(), 3);
    let stepped = send(&mut net, 10, 0, vec![to(3)]);
    assert_eq!(
        stepped.notes,
        vec![
            (to(3), Reason::Condition),
            (to(2), Reason::Condition),
            (to(2), Reason::Condition),
            (to(3), Reason::Condition),
        ]
    );
    assert_eq!(stepped.wake, None);
    assert_eq!(net.held(), 0);
    assert!(accounted(&net));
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
    let mut net = network(config);
    assert_eq!(send(&mut net, 0, 0, vec![sample()]).wake, Some(112));
}

#[test]
fn an_overdue_packet_asks_for_a_step_now() {
    let mut net = network(three());
    send(&mut net, 0, 0, vec![sample()]);
    assert_eq!(wake(&mut net, 30), Some(30));
    // An earlier time does not move the clock back.
    assert_eq!(wake(&mut net, 3), Some(30));
    assert_eq!(net.now(), Time(30));
}

#[test]
fn a_due_time_past_the_clock_is_still_the_wake() {
    let mut config: Config = Config::new();
    let slow = Link {
        delay: u64::MAX,
        holds: 1,
    };
    assert_eq!(config.attach(slow), 0);
    assert_eq!(config.attach(slow), 1);
    assert!(config.route(prefix(v4(10, 0, 0, 2), 32), 1));
    let mut net = network(config);
    let due = 2 * u128::from(u64::MAX);
    assert_eq!(send(&mut net, 0, 0, vec![sample()]).wake, Some(due));
    assert_eq!(wake(&mut net, u64::MAX), Some(due));
    assert_eq!(pull(&mut net, 1), None);
}

#[test]
fn pulls_follow_due_time_then_order_taken_across_many_packets() {
    let mut stream = fictionet_core::Stream::new([7; 32]);
    let mut config: Config = Config::new();
    assert_eq!(
        config.attach(Link {
            delay: 0,
            holds: 72
        }),
        0
    );
    let mut delays = [0u64; 8];
    for (port, delay) in delays.iter_mut().enumerate().skip(1) {
        *delay = stream.random_below(40);
        let link = Link {
            delay: *delay,
            holds: 8,
        };
        assert_eq!(config.attach(link), port);
    }
    assert!(config.route(prefix(v4(10, 0, 0, 0), 24), 0));
    let mut net: Small = Network::new(config);
    let mut expected = Vec::new();
    let mut now = 0;
    for ordinal in 0..56u64 {
        now += stream.random_below(3);
        let source = 1 + (ordinal % 7) as usize;
        let mut packet = sample();
        packet[12] = ordinal as u8;
        let mut inputs = FromIter(vec![packet.clone()].into_iter());
        let (accepted, _) = net
            .at(source)
            .step(Time(now), &mut inputs, &mut |_: Dropped<Vec<u8>>| {
                panic!("nothing is dropped")
            });
        assert!(accepted);
        expected.push((now + delays[source], ordinal, source, packet));
    }
    expected.sort();
    let mut inputs = FromIter(Vec::<Vec<u8>>::new().into_iter());
    net.at(0)
        .step(Time(now + 40), &mut inputs, &mut |_: Dropped<Vec<u8>>| {});
    for (_, ordinal, source, packet) in expected {
        assert_eq!(
            net.at(0).next(),
            Some(Delivery {
                source,
                ordinal,
                packet
            })
        );
    }
    assert_eq!(net.at(0).next(), None);
    assert_eq!(net.held(), 0);
}

#[test]
fn a_step_takes_every_packet_however_many() {
    let mut config: Config = Config::new();
    assert_eq!(config.attach(Link { delay: 0, holds: 2 }), 0);
    assert!(config.route(prefix(v4(10, 0, 0, 0), 24), 0));
    let mut net = network(config);
    let packets = (0..100).map(|_| sample()).collect();
    let stepped = send(&mut net, 0, 0, packets);
    assert_eq!(stepped.left, 0);
    assert_eq!(stepped.notes.len(), 98);
    assert_eq!(net.held(), 2);
    let malformed = (0..100).map(|_| vec![1]).collect();
    let stepped = send(&mut net, 0, 0, malformed);
    assert_eq!(stepped.left, 0);
    assert_eq!(stepped.notes.len(), 100);
    assert_eq!(net.taken(), 200);
    assert!(accounted(&net));
}

#[test]
fn routes_match_on_prefix_bits_only_in_their_family() {
    let mut config: Config = Config::new();
    for port in 0..4 {
        assert_eq!(config.attach(Link { delay: 0, holds: 1 }), port);
    }
    // Bits past the prefix length do not matter.
    assert!(config.route(prefix(v4(10, 0, 0, 255), 24), 1));
    assert!(config.route(prefix(v4(10, 0, 0, 128), 25), 2));
    assert!(config.route(prefix(Address::V6(0), 0), 3));
    assert!(config.route(prefix(Address::V6(1 << 127), 1), 0));
    assert_eq!(config.port_for(v4(10, 0, 0, 7)), Some(1));
    assert_eq!(config.port_for(v4(10, 0, 0, 200)), Some(2));
    assert_eq!(config.port_for(v4(10, 0, 1, 7)), None);
    assert_eq!(config.port_for(Address::V6(5)), Some(3));
    assert_eq!(config.port_for(Address::V6(u128::MAX)), Some(0));
}

#[test]
fn of_overlapping_windows_the_first_added_decides() {
    let mut config: Config = Config::new();
    assert_eq!(config.attach(Link { delay: 0, holds: 1 }), 0);
    assert_eq!(config.attach(Link { delay: 0, holds: 1 }), 1);
    let window = Window {
        from: 0,
        to: 1,
        start: Time(0),
        stop: Some(Time(10)),
        effect: Condition::Open(5),
    };
    assert!(config.add_window(window));
    assert!(config.add_window(Window {
        start: Time(5),
        stop: Some(Time(20)),
        effect: Condition::Drop,
        ..window
    }));
    assert!(config.add_window(Window {
        from: 1,
        to: 0,
        stop: None,
        effect: Condition::Hold,
        ..window
    }));
    let pair = config.pair(0, 1).unwrap();
    assert_ne!(config.pair(1, 0), Some(pair));
    assert!(config.pair(1, 0).is_some());
    assert_eq!(config.pair(0, 0), None);
    let cases = [
        (3, Condition::Open(5), Some(Time(5))),
        (7, Condition::Open(5), Some(Time(10))),
        (15, Condition::Drop, Some(Time(20))),
        (25, Condition::Open(0), None),
    ];
    for (now, effect, until) in cases {
        let phase = config.phase(pair, Time(now));
        assert_eq!((phase.effect, phase.until), (effect, until));
    }
}

#[test]
fn a_boundary_an_earlier_window_hides_wakes_but_releases_nothing() {
    let mut config = three();
    let hold = Window {
        from: 0,
        to: 1,
        start: Time(0),
        stop: None,
        effect: Condition::Hold,
    };
    assert!(config.add_window(hold));
    assert!(config.add_window(Window {
        start: Time(5),
        stop: Some(Time(10)),
        effect: Condition::Open(0),
        ..hold
    }));
    let mut net = network(config);
    assert_eq!(send(&mut net, 0, 0, vec![sample()]).wake, Some(5));
    assert_eq!(wake(&mut net, 5), Some(10));
    assert_eq!(pull(&mut net, 1), None);
    assert_eq!(wake(&mut net, 10), None);
    assert_eq!(pull(&mut net, 1), None);
    assert_eq!(net.held(), 1);
    assert!(accounted(&net));
}

#[test]
fn only_pairs_with_held_packets_wake_the_network() {
    let mut config = three();
    assert!(config.add_window(Window {
        from: 0,
        to: 2,
        start: Time(3),
        stop: Some(Time(4)),
        effect: Condition::Drop,
    }));
    assert!(config.add_window(Window {
        from: 0,
        to: 1,
        start: Time(0),
        stop: Some(Time(20)),
        effect: Condition::Hold,
    }));
    let mut net = network(config);
    assert_eq!(send(&mut net, 0, 0, vec![sample()]).wake, Some(20));
}

#[test]
fn the_wake_follows_the_earliest_link_as_packets_are_pulled() {
    let mut config: Config = Config::new();
    assert_eq!(config.attach(Link { delay: 0, holds: 4 }), 0);
    assert_eq!(
        config.attach(Link {
            delay: 10,
            holds: 4
        }),
        1
    );
    assert_eq!(config.attach(Link { delay: 3, holds: 4 }), 2);
    assert!(config.route(prefix(v4(10, 0, 0, 1), 32), 1));
    assert!(config.route(prefix(v4(10, 0, 0, 2), 32), 2));
    let mut net = network(config);
    assert_eq!(send(&mut net, 0, 0, vec![to(1), to(2)]).wake, Some(3));
    assert_eq!(wake(&mut net, 3), Some(3));
    assert_eq!(pull(&mut net, 2), Some(to(2)));
    assert_eq!(wake(&mut net, 3), Some(10));
    assert_eq!(pull(&mut net, 1), None);
    assert_eq!(wake(&mut net, 10), Some(10));
    assert_eq!(pull(&mut net, 1), Some(to(1)));
    assert_eq!(wake(&mut net, 10), None);
    assert!(accounted(&net));
}
