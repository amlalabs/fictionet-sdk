use std::num::NonZeroU8;
use std::sync::Arc;

use fictionet::stdlib::layer::{Admit, Budget, ChargedBytes, Driver, PacketCommand};
use fictionet::stdlib::network::ip;
use fictionet::{Packet, Seed, SeededEntropy};
use fictionet_custom_ip::HopLimit;

#[test]
fn rewriting_a_packet_keeps_its_reservation_until_delivery() {
    let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
    for (source, destination) in [("10.0.0.1", "10.0.0.2"), ("fd00::1", "fd00::2")] {
        let packet = ip::packet(
            source.parse().unwrap(),
            destination.parse().unwrap(),
            ip::protocol::UDP,
            &[0; 8],
        )
        .to_vec();
        let capacity = packet.len();
        let budget = Budget::new(capacity);
        let chunk = ChargedBytes::copy_of(&budget, &packet)
            .unwrap()
            .into_chunk();
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut driver = Driver::new(
            HopLimit::new(NonZeroU8::new(37).unwrap()),
            Arc::new(SeededEntropy::new(Seed::from_u64(7))),
            budget.clone(),
            fictionet::time::Instant::ZERO,
        );
        assert!(matches!(
            world.enter(driver.now(), |room| driver
                .command(room, PacketCommand::Send(Packet::from_chunk(chunk)))),
            Ok(Admit::Taken)
        ));
        assert_eq!(budget.used(), capacity);
        let mut delivered = false;
        assert!(
            world.enter(driver.now(), |room| driver.send_below(room, |command| {
                let PacketCommand::Send(chunk) = command else {
                    panic!("packet expected")
                };
                assert_eq!(chunk.chunk().charged(), capacity);
                assert_eq!(budget.used(), capacity);
                assert!(ip::Header::parse_whole(&chunk).is_some());
                delivered = true;
                Admit::Taken
            }))
        );
        assert!(delivered);
        assert_eq!(budget.used(), 0);
    }
}

#[test]
fn a_shared_packet_waits_for_copy_budget_without_losing_ownership() {
    let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
    let packet = ip::packet(
        "10.0.0.1".parse().unwrap(),
        "10.0.0.2".parse().unwrap(),
        ip::protocol::UDP,
        &[0; 8],
    )
    .to_vec();
    let capacity = packet.len();
    let budget = Budget::new(capacity);
    let mut retained = ChargedBytes::copy_of(&budget, &packet)
        .unwrap()
        .into_chunk();
    let chunk = retained.split_to(retained.len());
    let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
    let mut driver = Driver::new(
        HopLimit::new(NonZeroU8::new(37).unwrap()),
        Arc::new(SeededEntropy::new(Seed::from_u64(8))),
        budget.clone(),
        fictionet::time::Instant::ZERO,
    );
    assert!(matches!(
        world.enter(driver.now(), |room| driver
            .command(room, PacketCommand::Send(Packet::from_chunk(chunk)))),
        Ok(Admit::Taken)
    ));
    assert!(!world.enter(driver.now(), |room| {
        driver.send_below(room, |_| panic!("an unreserved copy cannot be delivered"))
    }));
    assert_eq!(budget.used(), capacity);
    drop(retained);
    assert!(
        world.enter(driver.now(), |room| driver.send_below(room, |command| {
            let PacketCommand::Send(chunk) = command else {
                panic!("packet expected")
            };
            assert_eq!(chunk[8], 37);
            assert!(chunk.chunk().charged() >= chunk.len());
            Admit::Taken
        }))
    );
    assert_eq!(budget.used(), 0);
}
