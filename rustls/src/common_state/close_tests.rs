//! Nothing is protected or sent after a side's `close_notify` or a fatal
//! alert (RFC 8446 sections 6.1 and 6.2): not a reply to the peer's
//! KeyUpdate request, not plaintext the application writes, and not a
//! `close_notify` the application asks for after a fatal alert came in.

use alloc::vec::Vec;
use std::io::{self, Write};

use fictionet_buf::Fork;

use crate::budget::tests::{client, from_client, handshake, server_config};
use crate::client::ClientConnection;
use crate::enums::AlertDescription;
use crate::server::ServerConnection;
use crate::suites::ConnectionTrafficSecrets;
use crate::sync::Arc;
use crate::version::TLS13;
use crate::{Error, RunState};

/// A TLS 1.3 server and client past the handshake. The server's secrets
/// can be extracted, so a test can read the key it sends under.
fn connected() -> (ServerConnection, ClientConnection, RunState) {
    let mut shared = crate::run_state::test_state();
    let mut config = (*server_config()).clone();
    config.enable_secret_extraction = true;
    let mut server = ServerConnection::new(Arc::new(config), &mut shared).unwrap();
    let mut client = client(&TLS13, &mut shared);
    handshake(&mut server, &mut client, &mut shared);
    assert!(!server.is_handshaking() && !client.is_handshaking());
    (server, client, shared)
}

/// Everything `server` has to send.
fn from_server(server: &mut ServerConnection) -> Vec<u8> {
    let mut wire = Vec::new();
    while server.wants_write() {
        server.write_tls(&mut wire).unwrap();
    }
    wire
}

/// The key the server sends under now, read from a fork of it.
fn sending_key(server: &ServerConnection) -> Vec<u8> {
    let (_, secrets) = server.fork().dangerous_extract_secrets().unwrap().tx;
    match secrets {
        ConnectionTrafficSecrets::Aes128Gcm { key, .. }
        | ConnectionTrafficSecrets::Aes256Gcm { key, .. }
        | ConnectionTrafficSecrets::Chacha20Poly1305 { key, .. } => key.as_ref().to_vec(),
    }
}

/// The client's KeyUpdate with update_requested reaches a server that sent
/// its close_notify: the server neither answers nor moves to a new sending
/// key, and has nothing more to send.
#[test]
fn a_key_update_request_after_close_notify_is_not_answered() {
    let (mut server, mut client, mut shared) = connected();
    assert!(server.send_close_notify());
    assert!(!from_server(&mut server).is_empty());
    let key = sending_key(&server);

    client.refresh_traffic_keys().unwrap();
    let mut wire = &from_client(&mut client)[..];
    while !wire.is_empty() {
        server.read_tls(&mut wire).unwrap();
        server.process_new_packets(&mut shared).unwrap();
    }

    assert_eq!(
        sending_key(&server),
        key,
        "the server took new sending keys"
    );
    assert!(from_server(&mut server).is_empty());
    assert_eq!(server.refresh_traffic_keys(), Err(Error::SendingClosed));
    assert_eq!(
        sending_key(&server),
        key,
        "the server took new sending keys"
    );
}

/// Plaintext written after close_notify is refused, and nothing is sent.
#[test]
fn plaintext_written_after_close_notify_is_refused() {
    let (mut server, mut client, _) = connected();
    assert!(client.send_close_notify());
    assert!(!from_client(&mut client).is_empty());

    let error = client.writer().write(b"after close").unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::BrokenPipe);
    assert!(from_client(&mut client).is_empty());

    assert!(server.send_close_notify());
    from_server(&mut server);
    assert!(server.writer().write(b"after close").is_err());
    assert!(from_server(&mut server).is_empty());
}

/// A fatal alert arrives; the application then asks for close_notify, and
/// nothing goes out: neither in the clear during the handshake, nor
/// protected after it.
#[test]
fn no_close_notify_after_a_received_fatal_alert() {
    // During the handshake: a fatal handshake_failure in the clear.
    let mut shared = crate::run_state::test_state();
    let mut client = client(&TLS13, &mut shared);
    from_client(&mut client);
    let alert = [0x15, 0x03, 0x03, 0x00, 0x02, 0x02, 40];
    client.read_tls(&mut &alert[..]).unwrap();
    assert_eq!(
        client.process_new_packets(&mut shared).unwrap_err(),
        Error::AlertReceived(AlertDescription::HandshakeFailure)
    );
    assert!(client.send_close_notify());
    assert!(from_client(&mut client).is_empty());

    // After it: the server fails on a corrupted record and sends a
    // protected bad_record_mac.
    let (mut server, mut client, mut shared) = connected();
    client.writer().write_all(b"some data").unwrap();
    let mut record = from_client(&mut client);
    let last = record.len() - 1;
    record[last] ^= 1;
    server.read_tls(&mut &record[..]).unwrap();
    assert!(server.process_new_packets(&mut shared).is_err());
    let alert = from_server(&mut server);
    client.read_tls(&mut &alert[..]).unwrap();
    assert_eq!(
        client.process_new_packets(&mut shared).unwrap_err(),
        Error::AlertReceived(AlertDescription::BadRecordMac)
    );
    assert!(client.send_close_notify());
    assert!(from_client(&mut client).is_empty());
    assert!(client.writer().write(b"x").is_err());
    assert!(from_client(&mut client).is_empty());
}
