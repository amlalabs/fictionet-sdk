use super::*;
use fictionet_core::{FromIter, SM, Source, Stream};

type Bytes = [u8; 20];

fn packet(to: [u8; 4], id: u16) -> Bytes {
    let [hi, lo] = id.to_be_bytes();
    let [a, b, c, d] = to;
    let mut bytes = [
        0x45, 0, 0, 20, hi, lo, 0, 0, 64, 17, 0, 0, 10, 0, 0, 1, a, b, c, d,
    ];
    let mut sum = 0u32;
    let mut i = 0usize;
    while let (Some(hi), Some(lo)) = (bytes.get(i), bytes.get(i.saturating_add(1))) {
        sum = sum.saturating_add(u32::from(u16::from_be_bytes([*hi, *lo])));
        i = i.saturating_add(2);
    }
    while sum > u32::from(u16::MAX) {
        sum = (sum & u32::from(u16::MAX)).saturating_add(sum >> 16);
    }
    let [hi, lo] = (!(sum as u16)).to_be_bytes();
    if let Some(byte) = bytes.get_mut(10) {
        *byte = hi;
    }
    if let Some(byte) = bytes.get_mut(11) {
        *byte = lo;
    }
    bytes
}

fn law(net: &Net<Bytes>, pulled: u64) {
    let drops = net.drops();
    let dropped = u128::from(drops.malformed) + u128::from(drops.unrouted) + u128::from(drops.full);
    assert_eq!(
        u128::from(net.taken()),
        u128::from(net.delivered()) + dropped + net.held() as u128
    );
    assert_eq!(u128::from(pulled) + net.notes.len() as u128, dropped);
}

fn packets(net: &mut Net<Bytes>) -> Option<Bytes> {
    Source::<Bytes>::next(net)
}

fn note(net: &mut Net<Bytes>) -> Option<Dropped> {
    Source::<Dropped>::next(net)
}

#[test]
fn prefix_routes_choose_the_longest_and_first_among_equals() {
    let mut net: Net<Bytes> = Net::new();
    let fallback = net.attach(Link { delay: 1, holds: 8 });
    let subnet = net.attach(Link { delay: 2, holds: 8 });
    let exact = net.attach(Link { delay: 3, holds: 8 });
    assert!(net.route(Address::V4([0; 4]), 0, fallback));
    assert!(net.route(Address::V4([10, 0, 0, 255]), 24, subnet));
    assert!(net.route(Address::V4([10, 0, 0, 7]), 32, exact));
    assert!(net.route(Address::V4([10, 0, 0, 1]), 24, exact));
    let before = net.routes.len();
    assert!(!net.route(Address::V4([0; 4]), 33, exact));
    assert!(!net.route(Address::V6([0; 16]), 129, exact));
    assert_eq!(net.routes.len(), before, "a refused route changes nothing");
    let mut last = 0u8;
    loop {
        let destination = Address::V4([10, 0, 0, last]);
        let port = if last == 7 { exact } else { subnet };
        assert_eq!(
            net.lookup(destination),
            Some(port),
            "host bits do not change a prefix match"
        );
        if last == u8::MAX {
            break;
        }
        last = last.saturating_add(1);
    }
    assert_eq!(net.lookup(Address::V4([11, 0, 0, 7])), Some(fallback));
    assert!(
        net.lookup(Address::V6([0; 16])).is_none(),
        "families do not match"
    );
    assert!(net.route(Address::V6([0; 16]), 0, fallback));
    let v6 = [0x20, 1, 0xd, 0xb8, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    assert!(net.route(Address::V6(v6), 33, subnet));
    let mut changed = v6;
    if let Some(last) = changed.last_mut() {
        *last = 255;
    }
    assert_eq!(net.lookup(Address::V6(changed)), Some(subnet));
    if let Some(byte) = changed.get_mut(4) {
        *byte = 0x7f;
    }
    assert_eq!(net.lookup(Address::V6(changed)), Some(fallback));
}

#[test]
fn drop_notes_keep_take_order_and_the_counted_place() -> Result<(), &'static str> {
    let mut net: Net<Bytes> = Net::new();
    let source = net.attach(Link { delay: 0, holds: 0 });
    assert!(net.route(Address::V4([10, 0, 0, 1]), 32, source));
    let cases = [
        (Time(3), source, None, Place::Malformed),
        (
            Time(2),
            source,
            Some(Address::V4([11, 0, 0, 1])),
            Place::Unrouted,
        ),
        (
            Time(1),
            source,
            Some(Address::V4([10, 0, 0, 1])),
            Place::Full,
        ),
    ];
    for (at, from, to, _) in cases {
        net.arrive(
            at,
            Sent {
                from,
                to,
                packet: [0; 20],
            },
        );
        law(&net, 0);
    }
    let mut pulled = 0u64;
    for (at, from, to, place) in cases {
        let Some(dropped) = note(&mut net) else {
            return Err("each drop retains a note");
        };
        assert!(
            dropped.at == at && dropped.from == from && dropped.to == to && dropped.place == place
        );
        pulled = pulled.saturating_add(1);
        law(&net, pulled);
    }
    assert!(note(&mut net).is_none(), "one note per drop");
    law(&net, pulled);
    Ok(())
}

#[test]
fn seeded_operations_preserve_accounting_routing_and_delivery() {
    let mut random = Stream::new([73; 32]);
    let mut net: Net<Bytes> = Net::new();
    let a = net.attach(Link { delay: 3, holds: 7 });
    let b = net.attach(Link {
        delay: 5,
        holds: 11,
    });
    assert!(net.route(Address::V4([10, 0, 0, 1]), 32, a));
    assert!(net.route(Address::V4([10, 0, 0, 2]), 32, b));
    let mut now = 0u64;
    let mut pulled = 0u64;
    let mut turn = 0u16;
    while turn < 4000 {
        match random.random_below(5) {
            0 | 1 => {
                let from = if random.random_below(2) == 0 { a } else { b };
                let last = random.random_below(4) as u8;
                let bytes = if last == 0 {
                    [0; 20]
                } else {
                    packet([10, 0, 0, last], turn)
                };
                let before = net.taken();
                net.at(from)
                    .step(Time(now), &mut FromIter([bytes].into_iter()));
                assert!(net.taken() > before, "a step consumes its input");
                for slot in &net.slots {
                    if let Slot::Held(flight) = slot
                        && flight.order > before
                    {
                        let port = if last == 1 { a } else { b };
                        let near = if from == a { 3u64 } else { 5u64 };
                        let far = if port == a { 3u64 } else { 5u64 };
                        assert!(last == 1 || last == 2, "only routed destinations are held");
                        assert_eq!(flight.port, port, "held at the destination's route");
                        assert_eq!(flight.due.0, now.saturating_add(near).saturating_add(far));
                    }
                }
            }
            2 => {
                let port = if random.random_below(2) == 0 { a } else { b };
                net.at(port);
                let before = net.held();
                let mut chosen: Option<(u64, u64)> = None;
                for slot in &net.slots {
                    if let Slot::Held(flight) = slot
                        && flight.port == port
                        && flight.due.0 <= now
                    {
                        let rank = (flight.due.0, flight.order);
                        if chosen.is_none() || Some(rank) < chosen {
                            chosen = Some(rank);
                        }
                    }
                }
                let output = packets(&mut net);
                assert_eq!(
                    output.is_some(),
                    chosen.is_some(),
                    "delivery is possible exactly when due"
                );
                if let Some(rank) = chosen {
                    assert!(net.held() < before, "delivery frees a held packet");
                    for slot in &net.slots {
                        if let Slot::Held(flight) = slot
                            && flight.port == port
                        {
                            assert!(
                                (flight.due.0, flight.order) >= rank,
                                "earliest due, then first taken"
                            );
                            assert_ne!(
                                (flight.due.0, flight.order),
                                rank,
                                "the selected packet left"
                            );
                        }
                    }
                }
            }
            3 => {
                if note(&mut net).is_some() {
                    pulled = pulled.saturating_add(1);
                }
            }
            _ => {
                now = now.saturating_add(random.random_below(7));
                net.tick(Time(now));
                if let Some(wake) = net.wake() {
                    assert!(wake.0 > now, "wake is in the future");
                    for slot in &net.slots {
                        if let Slot::Held(flight) = slot
                            && flight.due.0 > now
                        {
                            assert!(
                                wake.0 <= flight.due.0,
                                "wake is the earliest future due time"
                            );
                        }
                    }
                }
            }
        }
        law(&net, pulled);
        turn = turn.saturating_add(1);
    }
}
