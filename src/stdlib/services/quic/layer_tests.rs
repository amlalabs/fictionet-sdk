//! Tests that reach the layer's connection. The independent-peer crate
//! reuses `tests.rs` through the public API, so these live here.

use std::time::Duration;

use super::*;
use crate::stdlib::layer::{CommandOf, Driver, EventOf};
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

/// Moves one datagram `from` sent to `to`, completing its send, as from
/// `source`. A `lost` one never arrives. Returns whether one was sent.
pub(super) fn hop<A, B>(
    from: &mut Driver<A>,
    to: &mut Driver<B>,
    source: SocketAddr,
    lost: bool,
) -> bool
where
    A: Layer<Lower = Datagrams<SocketAddr>>,
    B: Layer<Lower = Datagrams<SocketAddr>>,
    A::Error: core::fmt::Debug,
    B::Error: core::fmt::Debug,
{
    let Some(DatagramCommand::Send(datagram)) = from.take_command() else {
        return false;
    };
    if datagram.wants_completion() {
        assert!(matches!(
            from.deliver(DatagramEvent::Sent(1)).unwrap(),
            Admit::Taken
        ));
    }
    if !lost {
        let event = DatagramEvent::Datagram(Datagram::new(datagram.into_parts().0, source));
        assert!(matches!(to.deliver(event).unwrap(), Admit::Taken));
    }
    true
}

/// An application on a QUIC connection that closes it once it is
/// connected, and is then done.
#[derive(Default)]
struct Closer {
    connected: bool,
    closed: bool,
}

impl Layer for Closer {
    type Lower = Quic;
    type Upper = crate::stdlib::layer::Top;
    type Report = ();
    type Timer = ();
    type Work = ();
    type Done = ();
    type Error = core::convert::Infallible;

    fn on_event(
        &mut self,
        _: &mut Env<'_, ()>,
        event: EventOf<Quic>,
    ) -> Result<Admit<EventOf<Quic>>, Self::Error> {
        self.connected |= matches!(event, MuxEvent::Control(ControlEvent::Connected));
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, ()>,
        command: core::convert::Infallible,
    ) -> Result<Admit<core::convert::Infallible>, Self::Error> {
        match command {}
    }

    fn take_command(&mut self, _: &mut Env<'_, ()>) -> Option<CommandOf<Quic>> {
        if !self.connected || self.closed {
            return None;
        }
        self.closed = true;
        Some(MuxCommand::control(ControlCommand::Close(
            VarInt::from_u32(0),
        )))
    }

    fn take_event(&mut self) -> Option<core::convert::Infallible> {
        None
    }

    fn is_terminal(&self) -> bool {
        self.closed
    }
}

/// A chain whose application closed its QUIC connection lives while the
/// connection drains, with the drain's timers, and ends when the drain
/// does.
#[test]
fn a_chain_over_a_draining_connection_ends_with_the_drain() {
    let entropy: Arc<dyn crate::Entropy> =
        Arc::new(crate::SeededEntropy::new(crate::Seed::from_u64(7)));
    let (client_config, server_config, endpoint) =
        crate::stdlib::services::quic::tests::configs(false);
    let scopes = ScopeSource::default();
    let epoch = EngineInstant::now();
    let client_at: SocketAddr = "127.0.0.1:4444".parse().unwrap();
    let server_at: SocketAddr = "127.0.0.1:4433".parse().unwrap();
    let layer = |server: Option<Arc<quinn_proto::ServerConfig>>| {
        let budget = Budget::new(8 << 20);
        let mut observe = crate::stdlib::layer::Observations::new(0);
        let mut env = Env::new(Instant::ZERO, entropy.as_ref(), &budget, &mut observe);
        let shared = crate::stdlib::services::quic::tests::run_state(&env);
        let mut layer = QuicLayer::new(
            &scopes,
            &mut env,
            endpoint.clone(),
            server.clone(),
            epoch,
            16,
            |_| 0u32.into(),
            shared,
        )
        .unwrap();
        if server.is_none() {
            layer
                .connect(&mut env, client_config.clone(), server_at, "localhost")
                .unwrap();
        }
        (layer, budget)
    };
    let (quic, budget) = layer(None);
    let mut client = Driver::new(
        crate::stdlib::layer::Chain::new(quic, Closer::default()),
        entropy.clone(),
        budget,
        Instant::ZERO,
    );
    let (quic, budget) = layer(Some(Arc::new(server_config)));
    let mut server = Driver::new(quic, entropy.clone(), budget, Instant::ZERO);

    let mut drained_alive = false;
    for _ in 0..1000 {
        let mut moved = client.run().expect("the chain keeps the deadline rule");
        moved |= server.run().unwrap();
        while server.layer_mut().take_event().is_some() {
            moved = true;
        }
        while hop(&mut client, &mut server, client_at, false) {
            moved = true;
        }
        while hop(&mut server, &mut client, server_at, false) {
            moved = true;
        }
        let chain = client.layer();
        if chain.upper().is_terminal() && !chain.lower().is_terminal() {
            assert!(!chain.is_terminal(), "the drain keeps the chain alive");
            drained_alive |= client.deadline().is_some();
        }
        if chain.is_terminal() {
            break;
        }
        if !moved {
            let next = [client.deadline(), server.deadline()]
                .into_iter()
                .flatten()
                .min()
                .expect("a drain timer");
            client.set_now(next);
            server.set_now(next);
        }
    }
    assert!(drained_alive, "the chain kept its timers while draining");
    assert!(client.layer().is_terminal(), "the drain ended");
    assert_eq!(client.deadline(), None);
}
