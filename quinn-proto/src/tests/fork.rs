//! Forks of a connection's parts run on as the originals would
//!
//! A connection does not fork whole yet: its budget charges and its TLS
//! session have no `Fork` so far. The parts that do are its congestion
//! controllers and its keys. A seeded run is repeated with one end's parts
//! replaced by their forks at one turn, during or right after the handshake or in the
//! middle of a transfer, and the run that follows must be the straight
//! run's turn for turn. One end at a time, so the other end's original keys
//! check every packet the forks protect, and protect every packet the forks
//! open. Nothing in a pair's runs differs but the TLS randomness, and the
//! server signs with Ed25519, so every packet has the same size in each
//! run.

use std::sync::Arc;

use super::*;
use crate::congestion::{BbrConfig, ControllerConfig, CubicConfig, NewRenoConfig};
use crate::version::{VersionList, QUIC_V1, QUIC_V2};

/// What one turn of a run left on both ends
#[derive(Debug, PartialEq)]
struct Turn {
    client: End,
    server: End,
    /// Stream bytes the server has read so far
    delivered: usize,
}

/// What a turn left on one end
#[derive(Debug, PartialEq)]
struct End {
    handshaking: bool,
    version: u32,
    crypto_received: u64,
    window: u64,
    ssthresh: Option<u64>,
    pacing_rate: Option<u64>,
    in_flight: u64,
    sent: (u64, u64),
    received: (u64, u64),
    lost: (u64, u64),
    congestion_events: u64,
    rtt: Duration,
}

impl End {
    fn of(conn: &mut Connection) -> Self {
        let metrics = conn.congestion_state().metrics();
        let stats = conn.stats();
        Self {
            handshaking: conn.is_handshaking(),
            version: conn.version(),
            crypto_received: stats.frame_rx.crypto,
            window: conn.congestion_state().window(),
            ssthresh: metrics.ssthresh,
            pacing_rate: metrics.pacing_rate,
            in_flight: conn.bytes_in_flight(),
            sent: (stats.udp_tx.datagrams, stats.udp_tx.bytes),
            received: (stats.udp_rx.datagrams, stats.udp_rx.bytes),
            lost: (stats.path.lost_packets, stats.path.lost_bytes),
            congestion_events: stats.path.congestion_events,
            rtt: stats.path.rtt,
        }
    }
}

/// When a run puts forks in place of an end's parts
#[derive(Clone, Copy, Debug, PartialEq)]
enum Moment {
    /// Right after the handshake, before the transfer
    Handshake,
    /// After this turn of the transfer
    Turn(usize),
}

/// Turns of the transfer
const TURNS: usize = 160;
/// The turn after which the client updates its keys
const KEY_UPDATE: usize = 20;
/// What the client sends on one stream
const DATA: usize = 1024 * 1024;

/// The server's certificate and key: Ed25519, whose signatures all have
/// one size
struct Identity {
    cert: CertificateDer<'static>,
    key: PrivateKeyDer<'static>,
}

impl Identity {
    fn new() -> Self {
        let key = rcgen::KeyPair::generate_for(&rcgen::PKCS_ED25519).unwrap();
        let cert = rcgen::CertificateParams::new(vec!["localhost".into()])
            .unwrap()
            .self_signed(&key)
            .unwrap();
        Self {
            cert: cert.der().clone(),
            key: PrivateKeyDer::Pkcs8(key.serialize_der().into()),
        }
    }
}

/// One seeded run: a handshake, then a transfer of `DATA` bytes with a
/// datagram lost every seventh turn and a key update, recording each turn.
/// With `fork`, that end's parts are replaced by their forks at that moment.
fn run(
    identity: &Identity,
    controller: &ControllerConfig,
    fork: Option<(Side, Moment)>,
) -> Vec<Turn> {
    let (mut pair, client_config) = configured_pair(identity, controller, &[QUIC_V1, QUIC_V2]);
    let (client_ch, server_ch) = pair.connect_with(client_config);
    let fork_at = |pair: &mut Pair, now: Moment| match fork {
        Some((Side::Client, moment)) if moment == now => {
            pair.client_conn_mut(client_ch).fork_parts_in_place()
        }
        Some((Side::Server, moment)) if moment == now => {
            pair.server_conn_mut(server_ch).fork_parts_in_place()
        }
        _ => {}
    };
    let turn = |pair: &mut Pair, delivered: usize| Turn {
        client: End::of(pair.client_conn_mut(client_ch)),
        server: End::of(pair.server_conn_mut(server_ch)),
        delivered,
    };
    let mut turns = vec![turn(&mut pair, 0)];
    fork_at(&mut pair, Moment::Handshake);

    let data = vec![0x5a; DATA];
    let stream = pair.client_streams(client_ch).open(Dir::Uni).unwrap();
    let mut written = 0;
    let mut delivered = 0;
    let mut accepted = None;
    for at in 0..TURNS {
        if written < DATA {
            if let Ok(n) = pair.client_send(client_ch, stream).write(&data[written..]) {
                written += n;
            }
            if written == DATA {
                pair.client_send(client_ch, stream).finish().unwrap();
            }
        }
        pair.drive_client();
        if at % 7 == 3 {
            pair.server.inbound.pop_front();
        }
        if at == KEY_UPDATE {
            pair.client_conn_mut(client_ch).force_key_update();
        }
        pair.step();
        if accepted.is_none() {
            accepted = pair.server_streams(server_ch).accept(Dir::Uni);
        }
        if let Some(stream) = accepted {
            let mut recv = pair.server_recv(server_ch, stream);
            if let Ok(mut chunks) = recv.read(true) {
                while let Ok(Some(chunk)) = chunks.next(usize::MAX) {
                    delivered += chunk.bytes.len();
                }
                let _ = chunks.finalize();
            };
        }
        turns.push(turn(&mut pair, delivered));
        fork_at(&mut pair, Moment::Turn(at));
    }
    turns
}

fn configured_pair(
    identity: &Identity,
    controller: &ControllerConfig,
    versions: &[u32],
) -> (Pair, ClientConfig) {
    let mut transport = TransportConfig::default();
    transport.congestion_controller(*controller);
    let transport = Arc::new(transport);
    let mut server_config =
        server_config_with_cert(identity.cert.clone(), identity.key.clone_key());
    server_config.transport = transport.clone();
    let mut client_config = client_config_with_certs(vec![identity.cert.clone()]);
    client_config.transport_config(transport);
    client_config
        .version(QUIC_V1)
        .preferred_versions(VersionList::new(versions).unwrap());
    let mut endpoint = EndpointConfig::default();
    endpoint.rng_seed(Some([7; 32]));
    endpoint.supported_versions(versions.to_vec());
    let mut pair = Pair::new(Arc::new(endpoint), server_config);
    pair.latency = Duration::from_millis(10);

    (pair, client_config)
}

fn controllers() -> [ControllerConfig; 3] {
    [
        ControllerConfig::NewReno(NewRenoConfig::default()),
        ControllerConfig::Cubic(CubicConfig::default()),
        ControllerConfig::Bbr(BbrConfig::default()),
    ]
}

/// Fails at the first turn where `forked` and `straight` differ, naming it
fn assert_same_run<T: std::fmt::Debug + PartialEq>(forked: &[T], straight: &[T], what: &str) {
    assert_eq!(forked.len(), straight.len(), "{what}: the runs' lengths");
    if let Some((at, (forked, straight))) = forked
        .iter()
        .zip(straight)
        .enumerate()
        .find(|(_, (forked, straight))| forked != straight)
    {
        panic!("{what}: turn {at} differs\nforked:   {forked:?}\nstraight: {straight:?}");
    }
}

#[derive(Debug, PartialEq)]
struct HandshakeTurn {
    client: End,
    server: Option<End>,
    retained_initial: bool,
}

fn handshake_run(
    identity: &Identity,
    controller: &ControllerConfig,
    versions: &[u32],
    fork: Option<(Side, usize)>,
) -> Vec<HandshakeTurn> {
    let (mut pair, config) = configured_pair(identity, controller, versions);
    let client_ch = pair.begin_connect(config);
    let mut turns = Vec::new();
    let mut replayed_initial = false;
    let upgrade = versions[0] == QUIC_V2;
    loop {
        let previous_crypto = pair.server.connections.values().next().map(|conn| {
            (
                conn.negotiation_key_addresses().is_some(),
                conn.stats().frame_rx.crypto,
            )
        });
        let active = pair.step();
        let server_ch = pair.server.connections.keys().next().copied();
        let server = server_ch.map(|ch| End::of(pair.server_conn_mut(ch)));
        let retained_initial = server_ch.is_some_and(|ch| {
            pair.server_conn_mut(ch)
                .negotiation_key_addresses()
                .is_some()
        });
        if let (Some((true, before)), Some(server)) = (previous_crypto, &server) {
            replayed_initial |= server.crypto_received > before;
        }
        // Losing the server's answer keeps the client in its original
        // version until the server reads a retransmission with retained keys.
        if upgrade && !replayed_initial {
            pair.client.inbound.clear();
        }
        let client = End::of(pair.client_conn_mut(client_ch));
        let connected =
            !client.handshaking && server.as_ref().is_some_and(|server| !server.handshaking);
        turns.push(HandshakeTurn {
            client,
            server,
            retained_initial,
        });
        if let Some((side, at)) = fork.filter(|(_, at)| *at == turns.len() - 1) {
            let conn = match side {
                Side::Client => pair.client_conn_mut(client_ch),
                Side::Server => pair.server_conn_mut(server_ch.unwrap()),
            };
            let before = conn.negotiation_key_addresses();
            conn.fork_parts_in_place();
            let after = conn.negotiation_key_addresses();
            assert_eq!(before.is_some(), after.is_some());
            if let (Some(before), Some(after)) = (before, after) {
                for (before, after) in before.into_iter().zip(after) {
                    assert_ne!(
                        before, after,
                        "{side:?} Initial key was shared at turn {at}"
                    );
                }
            }
        }
        if connected {
            break;
        }
        assert!(active, "the handshake stopped before both ends connected");
        assert!(turns.len() < 100, "the handshake did not complete");
    }
    assert!(
        !upgrade || replayed_initial,
        "the server must read a retransmitted version 1 Initial"
    );
    let server_ch = pair.server.assert_accept();
    pair.finish_connect(client_ch, server_ch);
    assert_eq!(pair.client_conn_mut(client_ch).version(), versions[0]);
    assert_eq!(pair.server_conn_mut(server_ch).version(), versions[0]);
    let data = b"data protected after the forked handshake";
    let stream = pair.client_streams(client_ch).open(Dir::Uni).unwrap();
    assert_eq!(
        pair.client_send(client_ch, stream).write(data).unwrap(),
        data.len()
    );
    pair.client_send(client_ch, stream).finish().unwrap();
    pair.drive();
    assert_eq!(
        pair.server_streams(server_ch).accept(Dir::Uni),
        Some(stream)
    );
    let mut recv = pair.server_recv(server_ch, stream);
    let mut chunks = recv.read(true).unwrap();
    let mut received = Vec::new();
    while let Some(chunk) = chunks.next(usize::MAX).unwrap() {
        received.extend_from_slice(&chunk.bytes);
    }
    let _ = chunks.finalize();
    assert_eq!(received, data);
    turns
}

#[test]
fn forks_at_every_step_of_the_handshake_run_on_as_the_straight_run() {
    let _guard = subscribe();
    let identity = Identity::new();
    for controller in controllers() {
        for versions in [[QUIC_V1, QUIC_V2], [QUIC_V2, QUIC_V1]] {
            let straight = handshake_run(&identity, &controller, &versions, None);
            if versions[0] == QUIC_V2 {
                assert!(straight.iter().any(|turn| turn.retained_initial));
            }
            for side in [Side::Client, Side::Server] {
                for (at, turn) in straight.iter().enumerate() {
                    if side == Side::Server && turn.server.is_none() {
                        continue;
                    }
                    let forked = handshake_run(&identity, &controller, &versions, Some((side, at)));
                    let what = format!(
                        "{controller:?}, {side:?}, versions {versions:x?}, handshake turn {at}"
                    );
                    assert_same_run(&forked, &straight, &what);
                }
            }
        }
    }
}

/// The straight run repeats, and takes long enough for the forks to
/// matter: data is still moving, packets are lost and windows still
/// change at the turns the forks are taken
#[test]
fn the_seeded_run_repeats_and_moves_data_through_every_fork_turn() {
    let _guard = subscribe();
    let identity = Identity::new();
    for controller in controllers() {
        let straight = run(&identity, &controller, None);
        let again = run(&identity, &controller, None);
        assert_same_run(&again, &straight, &format!("{controller:?} run again"));
        let (middle, last) = (&straight[TURNS / 2], straight.last().unwrap());
        assert!(
            middle.delivered < last.delivered && last.delivered < DATA,
            "{controller:?} delivered {} by the middle and {} by the end",
            middle.delivered,
            last.delivered
        );
        assert!(
            middle.client.lost.0 > 0 && middle.client.lost.0 < last.client.lost.0,
            "{controller:?} lost {:?} by the middle and {:?} by the end",
            middle.client.lost,
            last.client.lost
        );
        let windows: std::collections::BTreeSet<u64> =
            straight.iter().map(|turn| turn.client.window).collect();
        assert!(windows.len() > 2, "{controller:?} windows {windows:?}");
    }
}

#[test]
fn forks_after_the_handshake_run_on_as_the_straight_run() {
    let _guard = subscribe();
    let identity = Identity::new();
    for controller in controllers() {
        let straight = run(&identity, &controller, None);
        for side in [Side::Client, Side::Server] {
            let forked = run(&identity, &controller, Some((side, Moment::Handshake)));
            let what = format!("{controller:?}, {side:?} forked after the handshake");
            assert_same_run(&forked, &straight, &what);
        }
    }
}

#[test]
fn forks_at_every_turn_of_the_transfer_run_on_as_the_straight_run() {
    let _guard = subscribe();
    let identity = Identity::new();
    for controller in controllers() {
        let straight = run(&identity, &controller, None);
        for side in [Side::Client, Side::Server] {
            for at in 0..TURNS {
                let forked = run(&identity, &controller, Some((side, Moment::Turn(at))));
                let what = format!("{controller:?}, {side:?} forked after turn {at}");
                assert_same_run(&forked, &straight, &what);
            }
        }
    }
}
