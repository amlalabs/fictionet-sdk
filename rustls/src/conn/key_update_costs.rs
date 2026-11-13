use std::io::{Read, Write};

use crate::budget::costs::cost::{Charged, Costs, Linear};
use crate::budget::testing::Limit;
use crate::budget::tests::{client, from_client, server_config, to_client, to_server};
use crate::common_state::State;
use crate::{ClientConnection, Error, ServerConnection};

fn connected() -> (
    ServerConnection,
    ClientConnection,
    crate::sync::Arc<Limit>,
    crate::RunState,
) {
    let mut shared = crate::run_state::test_state();
    let limit = Limit::new(1 << 20);
    let mut server = ServerConnection::with_budget(
        server_config(),
        crate::budget::BudgetHandle::from_shared(limit.clone()),
        &mut shared,
    )
    .unwrap();
    let mut client = client(&crate::version::TLS13, &mut shared);
    while client.is_handshaking() || server.is_handshaking() || server.wants_write() {
        to_server(&mut server, &from_client(&mut client), 1000, &mut shared);
        to_client(&mut server, &mut client, &mut shared);
    }
    (server, client, limit, shared)
}

fn state_address(server: &ServerConnection) -> *const () {
    let state: *const crate::server::state::NextState<'static> =
        &**server.core.state.as_ref().unwrap();
    state.cast()
}

#[cfg(feature = "tls12")]
#[test]
fn premature_key_update_leaves_the_handshake_usable() {
    let mut shared = crate::run_state::test_state();
    for version in [&crate::version::TLS12, &crate::version::TLS13] {
        let mut server = ServerConnection::new(server_config(), &mut shared).unwrap();
        let mut client = client(version, &mut shared);
        assert_eq!(
            server.refresh_traffic_keys(),
            Err(Error::HandshakeNotComplete)
        );
        assert_eq!(
            client.refresh_traffic_keys(),
            Err(Error::HandshakeNotComplete)
        );
        while client.is_handshaking() || server.is_handshaking() || server.wants_write() {
            to_server(&mut server, &from_client(&mut client), 1000, &mut shared);
            to_client(&mut server, &mut client, &mut shared);
        }
        client.writer().write_all(b"connected").unwrap();
        to_server(&mut server, &from_client(&mut client), 1000, &mut shared);
        let mut data = [0; 9];
        server.reader().read_exact(&mut data).unwrap();
        assert_eq!(&data, b"connected");
    }
}

#[test]
fn received_key_update_refuses_crypto_before_touching_ciphertext() {
    let (mut server, mut client, limit, mut shared) = connected();
    client.refresh_traffic_keys().unwrap();
    let wire = from_client(&mut client);
    let mut rest = &wire[..];
    while !rest.is_empty() {
        assert!(server.read_tls(&mut rest).unwrap() > 0);
    }
    let ciphertext = server.deframer_buffer.filled().to_vec();
    let sequence = server.core.common_state.record_layer.read_seq();
    let address = state_address(&server);
    let needed = server
        .core
        .state
        .as_ref()
        .unwrap()
        .crypto_room()
        .unwrap()
        .bytes;
    assert!(needed > 0);
    // Admit every other gate so the missing byte belongs to crypto even
    // if a regression moves its reservation after record decryption.
    let request = crate::msgs::message::Message::build_key_update_request();
    let crate::msgs::message::MessagePayload::HandshakeFlight(encoded) = &request.payload else {
        panic!("expected a key update handshake");
    };
    let core = &mut server.core;
    assert!(core.common_state.reserve_step(0.into()));
    assert!(core.common_state.reserve_plaintext());
    assert!(core
        .common_state
        .reserve_handshake_spans(&mut core.hs_deframer));
    assert!(core.common_state.reserve_parse(encoded.bytes().len()));
    drop(request);
    limit.set_limit(limit.used() + needed - 1);
    let mut costs = Costs::new("received key update crypto refusal");
    costs.step(
        0,
        0,
        Linear {
            num: 0,
            den: 1,
            fixed: 0,
        },
        || {
            server.process_new_packets(&mut shared).unwrap();
            assert!(server.wants_budget());
            assert_eq!(server.deframer_buffer.filled(), ciphertext);
            assert_eq!(server.core.common_state.record_layer.read_seq(), sequence);
            assert_eq!(state_address(&server), address);
            assert!(!server.wants_write());
            Charged::new((), 0)
        },
    );
    costs.print();
    limit.set_limit(1 << 20);
    server.process_new_packets(&mut shared).unwrap();
    assert!(!server.wants_budget());
    client.writer().write_all(b"new client key").unwrap();
    to_server(&mut server, &from_client(&mut client), 1000, &mut shared);
    let mut data = [0; 14];
    server.reader().read_exact(&mut data).unwrap();
    assert_eq!(&data, b"new client key");
    server.writer().write_all(b"new server key").unwrap();
    to_client(&mut server, &mut client, &mut shared);
    client.reader().read_exact(&mut data).unwrap();
    assert_eq!(&data, b"new server key");
}

#[test]
fn requested_key_update_refuses_crypto_without_advancing_the_old_key() {
    let (mut server, mut client, limit, mut shared) = connected();
    let suite = server.negotiated_cipher_suite().unwrap().tls13().unwrap();
    let needed = suite.aead_alg.encrypter_size();
    assert!(needed > 0);
    assert!(server.core.common_state.reserve_step(0.into()));
    limit.set_limit(limit.used() + needed - 1);
    let sequence = server.core.common_state.record_layer.write_seq();
    let address = state_address(&server);
    let mut costs = Costs::new("requested key update crypto refusal");
    costs.step(
        0,
        0,
        Linear {
            num: 0,
            den: 1,
            fixed: 0,
        },
        || {
            assert_eq!(server.refresh_traffic_keys(), Err(Error::BudgetExhausted));
            assert_eq!(server.core.common_state.record_layer.write_seq(), sequence);
            assert_eq!(state_address(&server), address);
            assert!(!server.wants_write());
            Charged::new((), 0)
        },
    );
    costs.print();
    limit.set_limit(1 << 20);
    // The peer still authenticates data with the old key after refusal.
    server.writer().write_all(b"old key").unwrap();
    to_client(&mut server, &mut client, &mut shared);
    let mut old = [0; 7];
    client.reader().read_exact(&mut old).unwrap();
    assert_eq!(&old, b"old key");
    server.refresh_traffic_keys().unwrap();
    server.writer().write_all(b"new key").unwrap();
    to_client(&mut server, &mut client, &mut shared);
    client.reader().read_exact(&mut old).unwrap();
    assert_eq!(&old, b"new key");
    client.writer().write_all(b"new key").unwrap();
    to_server(&mut server, &from_client(&mut client), 1000, &mut shared);
    server.reader().read_exact(&mut old).unwrap();
    assert_eq!(&old, b"new key");
}

#[test]
fn understated_cipher_storage_is_a_terminal_provider_error() {
    let mut shared = crate::run_state::test_state();
    use crate::budget::crypto::{CryptoBox, CryptoRoom, InvalidCryptoBudget};
    use crate::crypto::cipher::{
        AeadKey, Iv, RecordDecrypter, RecordEncrypter, Tls13AeadAlgorithm,
        UnsupportedOperationError,
    };
    use crate::sync::Arc;
    use crate::{
        CipherSuiteCommon, ConnectionTrafficSecrets, SupportedCipherSuite, Tls13CipherSuite,
    };
    use alloc::boxed::Box;
    use alloc::vec;
    use core::sync::atomic::{AtomicBool, Ordering};

    struct Understated {
        inner: &'static dyn Tls13AeadAlgorithm,
        understate: Arc<AtomicBool>,
    }

    impl Tls13AeadAlgorithm for Understated {
        fn encrypter_size(&self) -> usize {
            if self.understate.load(Ordering::Relaxed) {
                0
            } else {
                self.inner.encrypter_size()
            }
        }
        fn decrypter_size(&self) -> usize {
            self.inner.decrypter_size()
        }
        fn encrypter(
            &self,
            key: AeadKey,
            iv: Iv,
            room: &mut CryptoRoom,
        ) -> Result<CryptoBox<RecordEncrypter>, InvalidCryptoBudget> {
            self.inner.encrypter(key, iv, room)
        }
        fn decrypter(
            &self,
            key: AeadKey,
            iv: Iv,
            room: &mut CryptoRoom,
        ) -> Result<CryptoBox<RecordDecrypter>, InvalidCryptoBudget> {
            self.inner.decrypter(key, iv, room)
        }
        fn key_len(&self) -> usize {
            self.inner.key_len()
        }
        fn extract_keys(
            &self,
            key: AeadKey,
            iv: Iv,
        ) -> Result<ConnectionTrafficSecrets, UnsupportedOperationError> {
            self.inner.extract_keys(key, iv)
        }
    }

    let config = server_config();
    let mut provider = (**config.crypto_provider()).clone();
    let original = provider
        .cipher_suites
        .iter()
        .find_map(SupportedCipherSuite::tls13)
        .unwrap();
    let understate = Arc::new(AtomicBool::new(false));
    let algorithm = Box::leak(Box::new(Understated {
        inner: original.aead_alg,
        understate: understate.clone(),
    }));
    let suite = Box::leak(Box::new(Tls13CipherSuite {
        common: CipherSuiteCommon {
            suite: original.common.suite,
            hash_provider: original.common.hash_provider,
            confidentiality_limit: original.common.confidentiality_limit,
        },
        hkdf_provider: original.hkdf_provider,
        aead_alg: algorithm,
        quic: original.quic,
    }));
    provider.cipher_suites = vec![SupportedCipherSuite::Tls13(suite)];
    let config = crate::ServerConfig::builder_with_provider(Arc::new(provider))
        .with_protocol_versions(&[&crate::version::TLS13])
        .unwrap()
        .with_no_client_auth()
        .with_cert_resolver(config.cert_resolver.clone());
    let mut server = ServerConnection::new(Arc::new(config), &mut shared).unwrap();
    let mut client = client(&crate::version::TLS13, &mut shared);
    while client.is_handshaking() || server.is_handshaking() || server.wants_write() {
        to_server(&mut server, &from_client(&mut client), 1000, &mut shared);
        to_client(&mut server, &mut client, &mut shared);
    }
    let sequence = server.core.common_state.record_layer.write_seq();
    understate.store(true, Ordering::Relaxed);
    assert_eq!(
        server.refresh_traffic_keys(),
        Err(Error::InvalidCryptoBudget)
    );
    assert_eq!(server.core.common_state.record_layer.write_seq(), sequence);
    assert!(matches!(server.core.state, Err(Error::InvalidCryptoBudget)));
    assert!(!server.wants_write());
    assert!(!server.wants_budget());
    assert!(matches!(
        server.process_new_packets(&mut shared),
        Err(Error::InvalidCryptoBudget)
    ));
}
