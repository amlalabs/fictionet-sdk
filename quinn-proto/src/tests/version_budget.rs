//! A connection's Initial keys under a budget
//!
//! A connection is charged once, when it opens, for every Initial key set
//! it may hold: its own and another version's, one of them while it is
//! derived. A budget without that room refuses the connection; with it, no
//! change of version waits for budget. A client's copy of a Retry is
//! charged on its own, and a refusal costs only that Retry.

use fictionet_buf::{Budget, Charge};

use super::*;
use crate::version::{VersionList, QUIC_V1, QUIC_V2};

/// What a connection's Initial keys are charged
fn key_room() -> usize {
    server_config().crypto.initial_keys_room()
}

/// A budget of `limit` bytes, with all but `room` of it held by the
/// returned charge
fn budget_with_room(room: usize) -> (Budget, Charge) {
    let limit = 1 << 20;
    let budget = Budget::new(limit);
    let hog = budget.charge(limit - room).unwrap();
    (budget, hog)
}

fn pair_with_server_versions(server_versions: &[u32]) -> Pair {
    let mut server_endpoint = EndpointConfig::default();
    server_endpoint.supported_versions(server_versions.to_vec());
    let client = Endpoint::new(Arc::new(EndpointConfig::default()), None, true, None);
    let server = Endpoint::new(
        Arc::new(server_endpoint),
        Some(Arc::new(server_config())),
        true,
        None,
    );
    Pair::new_from_endpoint(client, server)
}

fn client_in(version: u32, preferred: &[u32]) -> ClientConfig {
    let mut config = client_config();
    config
        .version(version)
        .preferred_versions(VersionList::new(preferred).unwrap());
    config
}

/// Steps the pair a few times, enough for the server to answer the first flight
fn exchange_first_flights(pair: &mut Pair) {
    for _ in 0..3 {
        pair.step();
    }
}

fn versions_sent_by(pair: &Pair, sender: Side) -> Vec<u32> {
    pair.long_versions
        .iter()
        .filter(|(side, _)| *side == sender)
        .map(|&(_, version)| version)
        .collect()
}

#[test]
fn a_server_without_room_for_a_connections_keys_refuses_it() {
    let _guard = subscribe();
    let mut pair = pair_with_server_versions(&[QUIC_V2, QUIC_V1]);
    let (budget, _hog) = budget_with_room(key_room() - 1);
    pair.server.endpoint.set_budget(&budget);
    let client_ch = pair.begin_connect(client_in(QUIC_V1, &[QUIC_V2, QUIC_V1]));
    pair.drive();
    assert_eq!(pair.server.endpoint.open_connections(), 0);
    assert_eq!(budget.used(), budget.limit() - (key_room() - 1));
    assert_matches!(
        pair.client_conn_mut(client_ch).poll(),
        Some(Event::ConnectionLost {
            reason: ConnectionError::ConnectionClosed(frame::ConnectionClose {
                error_code: TransportErrorCode::CONNECTION_REFUSED,
                ..
            })
        })
    );
}

#[test]
fn a_client_without_room_for_its_keys_does_not_connect() {
    let _guard = subscribe();
    let mut pair = Pair::default();
    let (budget, _hog) = budget_with_room(key_room() - 1);
    pair.client.endpoint.set_budget(&budget);
    let connected = pair.client.connect(
        pair.time,
        client_in(QUIC_V1, &[QUIC_V2, QUIC_V1]),
        pair.server.addr,
        "localhost",
    );
    assert_matches!(connected, Err(ConnectError::Budget));
    assert_eq!(budget.used(), budget.limit() - (key_room() - 1));
}

/// Opening a connection charges its keys' room and nothing else, and a
/// change of version, here an upgrade and a restart after Version
/// Negotiation followed by a Retry, needs no other charge for keys
#[test]
fn a_connection_pays_for_its_keys_when_it_opens() {
    let _guard = subscribe();
    for (server_versions, retry) in [(&[QUIC_V2, QUIC_V1][..], false), (&[QUIC_V2][..], true)] {
        let mut pair = pair_with_server_versions(server_versions);
        if retry {
            pair.server.handle_incoming = Box::new(validate_incoming);
        }
        let budget = Budget::new(1 << 20);
        pair.client.endpoint.set_budget(&budget);
        let client_ch = pair.begin_connect(client_in(QUIC_V1, &[QUIC_V1, QUIC_V2]));
        assert_eq!(budget.used(), key_room());
        pair.drive();
        let server_ch = pair.server.assert_accept();
        pair.finish_connect(client_ch, server_ch);
        assert_eq!(pair.client_conn_mut(client_ch).version(), QUIC_V2);
        assert_eq!(pair.server_conn_mut(server_ch).version(), QUIC_V2);
        drop(pair);
        assert_eq!(budget.used(), 0);
    }
}

#[test]
fn a_client_without_room_to_check_a_retry_discards_it_until_it_has() {
    let _guard = subscribe();
    let mut pair = Pair::default();
    pair.server.handle_incoming = Box::new(validate_incoming);
    // Room for the connection's keys, none for the copy of a Retry.
    let (budget, hog) = budget_with_room(key_room());
    pair.client.endpoint.set_budget(&budget);
    let client_ch = pair.begin_connect(client_in(QUIC_V2, &[QUIC_V2]));
    exchange_first_flights(&mut pair);
    // A Retry arrived; the client could not check or follow it, so the
    // server never saw its token.
    assert!(!versions_sent_by(&pair, Side::Server).is_empty());
    assert_eq!(pair.server.endpoint.open_connections(), 0);
    assert_eq!(budget.used(), budget.limit());

    drop(hog);
    pair.drive();
    let server_ch = pair.server.assert_accept();
    pair.finish_connect(client_ch, server_ch);
    assert_eq!(pair.client_conn_mut(client_ch).version(), QUIC_V2);
}

#[test]
fn a_server_retry_allocates_nothing_beyond_its_buffer() {
    use crate::cost::{Charged, Costs, Linear};
    let _guard = subscribe();
    let mut costs = Costs::new("QUIC Retry");
    for version in [QUIC_V1, QUIC_V2] {
        let mut pair = Pair::default();
        pair.begin_connect(client_in(version, &[version]));
        pair.client.drive(pair.time, pair.server.addr);
        let (_, datagram) = pair.client.outbound.pop_front().unwrap();
        let mut buf = Vec::with_capacity(MIN_INITIAL_SIZE.into());
        let Some(DatagramEvent::NewConnection(incoming)) = pair.server.endpoint.handle(
            pair.time,
            pair.client.addr,
            None,
            None,
            datagram.as_ref().into(),
            &mut buf,
        ) else {
            panic!("the first flight is a new connection");
        };
        buf.clear();
        // The token, the tag and the Pseudo-Packet live in `buf`.
        let input = buf.capacity();
        let nothing = Linear {
            num: 0,
            den: 1,
            fixed: 0,
        };
        let size = costs.step(input, 0, nothing, || {
            Charged::new(
                pair.server.endpoint.retry(incoming, &mut buf).unwrap().size,
                0,
            )
        });
        assert!(size > 0 && size <= buf.capacity());
    }
    costs.print();
}
