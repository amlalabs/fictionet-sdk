//! Tests that reach the layer's connection. The independent-peer crate
//! reuses `tests.rs` through the public API, so these live here.

use std::time::Duration;

use super::*;
use crate::stdlib::services::quic::tests::Pair;

#[test]
fn a_layer_that_ended_its_carrier_reports_no_deadline() {
    let mut pair = Pair::new();
    pair.handshake();
    pair.client
        .command(MuxCommand::control(ControlCommand::Close(
            VarInt::from_u32(0),
        )));
    pair.client.driver.run().unwrap();
    // A packet the server sent in a new key phase, before it heard the
    // close, reaches the closed client a millisecond later.
    let later = pair.client.driver.now() + Duration::from_millis(1);
    pair.client.driver.set_now(later);
    pair.server.driver.set_now(later);
    let (_, connection) = pair.server.driver.layer_mut().connection.as_mut().unwrap();
    connection.force_key_update();
    connection.ping();
    pair.server.driver.run().unwrap();
    assert!(Pair::transfer(&mut pair.server, &mut pair.client, false));
    for _ in 0..20 {
        pair.client.driver.run().unwrap();
        while pair.client.driver.layer_mut().take_event().is_some() {}
        while let Some(command) = pair.client.driver.take_command() {
            if let DatagramCommand::Send(_) = command {
                assert!(matches!(
                    pair.client.driver.deliver(DatagramEvent::Sent(1)).unwrap(),
                    Admit::Taken
                ));
            }
        }
        if pair.client.driver.layer().is_terminal() {
            break;
        }
        let deadline = pair.client.driver.deadline().expect("drain timer");
        pair.client.driver.set_now(deadline);
    }
    assert!(pair.client.driver.layer().is_terminal());
    // Every deadline a layer reports is one its driver can work off.
    while let Some(deadline) = pair.client.driver.deadline() {
        pair.client.driver.set_now(deadline);
        let moved = pair.client.driver.run().unwrap();
        let next = pair.client.driver.deadline();
        assert!(moved || next.is_none_or(|next| next > deadline));
    }
}
