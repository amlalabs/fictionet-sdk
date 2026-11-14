//! Whole-session measurements. Wire storage and shared configuration are
//! caller-owned; session construction, processing, keys handed to QUIC,
//! and cache insertions are measured. These are observations, not bounds.

use alloc::vec::Vec;
use pki_types::{CertificateDer, ServerName};

use super::alloc::{measuring_as, Owner};
use crate::budget::tests::server_config;
use crate::crypto::ring::default_provider;
use crate::sync::Arc;
use crate::{ClientConfig, ClientConnection, HandshakeKind, RootCertStore, ServerConnection};

struct Phase {
    owner: Owner,
    live: i128,
    peak: usize,
}

impl Default for Phase {
    fn default() -> Self {
        Self {
            owner: Owner::new(),
            live: 0,
            peak: 0,
        }
    }
}

impl Phase {
    fn run<T>(&mut self, role: &str, phase: &str, f: impl FnOnce() -> T) -> T {
        let (value, stats, left) = measuring_as(self.owner, f);
        let peak = self.live + stats.peak_live_bytes as i128;
        self.peak = self.peak.max(usize::try_from(peak.max(0)).unwrap());
        self.live += left;
        std::println!(
            "TLS phase role={role} phase={phase} peak={peak} held={} requested={}",
            self.live,
            stats.bytes_requested
        );
        value
    }
}

fn client_config(version: &'static crate::SupportedProtocolVersion) -> Arc<ClientConfig> {
    let mut roots = RootCertStore::empty();
    roots
        .add(CertificateDer::from(
            &include_bytes!("../../../test-ca/rsa-2048/ca.der")[..],
        ))
        .unwrap();
    Arc::new(
        ClientConfig::builder_with_provider(Arc::new(default_provider()))
            .with_protocol_versions(&[version])
            .unwrap()
            .with_root_certificates(roots)
            .with_no_client_auth(),
    )
}

#[test]
fn measure_tcp_full_and_resumed_sessions() {
    for version in [&crate::version::TLS12, &crate::version::TLS13] {
        measure_tcp(version);
    }
}

fn measure_tcp(version: &'static crate::SupportedProtocolVersion) {
    let mut shared = crate::run_state::test_state();
    let client_config = client_config(version);
    let server_config = server_config();
    let mut client_cost = Phase::default();
    let mut server_cost = Phase::default();
    let mut wire = Vec::with_capacity(1 << 18);
    for kind in [HandshakeKind::Full, HandshakeKind::Resumed] {
        std::println!("TLS transport=tcp version={version:?} handshake={kind:?}");
        let mut client = client_cost.run("client", "construct", || {
            ClientConnection::new(
                client_config.clone(),
                ServerName::try_from("testserver.com").unwrap(),
                &mut shared,
            )
            .unwrap()
        });
        let mut server = server_cost.run("server", "construct", || {
            ServerConnection::new(server_config.clone(), &mut shared).unwrap()
        });
        for _ in 0..8 {
            wire.clear();
            client_cost.run("client", "write", || client.write_tls(&mut wire).unwrap());
            if !wire.is_empty() {
                server_cost.run("server", "read/process", || {
                    let mut rest = &wire[..];
                    while !rest.is_empty() {
                        assert!(server.read_tls(&mut rest).unwrap() > 0);
                        server.process_new_packets(&mut shared).unwrap();
                    }
                });
            }
            wire.clear();
            server_cost.run("server", "write", || server.write_tls(&mut wire).unwrap());
            if !wire.is_empty() {
                client_cost.run("client", "read/process", || {
                    let mut rest = &wire[..];
                    while !rest.is_empty() {
                        assert!(client.read_tls(&mut rest).unwrap() > 0);
                        client.process_new_packets(&mut shared).unwrap();
                    }
                });
            }
            if !client.is_handshaking()
                && !server.is_handshaking()
                && !client.wants_write()
                && !server.wants_write()
            {
                break;
            }
        }
        assert_eq!(client.handshake_kind(), Some(kind));
        assert_eq!(server.handshake_kind(), Some(kind));
        assert!(!client.is_handshaking() && !server.is_handshaking());
        client_cost.run("client", "drop/session-cache-remains", || drop(client));
        server_cost.run("server", "drop/session-cache-remains", || drop(server));
    }
}

#[test]
fn measure_quic_full_and_resumed_sessions() {
    for version in [crate::quic::Version::V1, crate::quic::Version::V2] {
        let mut shared = crate::run_state::test_state();
        let client_config = client_config(&crate::version::TLS13);
        let server_config = server_config();
        let mut client_cost = Phase::default();
        let mut server_cost = Phase::default();
        let mut wire = Vec::with_capacity(1 << 18);
        for kind in [HandshakeKind::Full, HandshakeKind::Resumed] {
            std::println!("TLS transport=quic version={version:?} handshake={kind:?}");
            let mut client = client_cost.run("client", "construct", || {
                crate::quic::ClientConnection::new(
                    client_config.clone(),
                    version,
                    ServerName::try_from("testserver.com").unwrap(),
                    Vec::new(),
                    &mut shared,
                )
                .unwrap()
            });
            let mut server = server_cost.run("server", "construct", || {
                crate::quic::ServerConnection::new(
                    server_config.clone(),
                    version,
                    Arc::new(move |_| crate::quic::ServerAnswer {
                        version,
                        params: Vec::new(),
                    }),
                    &mut shared,
                )
                .unwrap()
            });
            // Retain handed-out keys as a QUIC connection does. The array
            // itself is inline; key allocations belong to their producer.
            let mut client_keys = [None, None];
            let mut server_keys = [None, None];
            let mut ck = 0;
            let mut sk = 0;
            for _ in 0..8 {
                wire.clear();
                client_cost.run("client", "write/keys", || {
                    if let Some(keys) = client.write_hs(&mut wire) {
                        client_keys[ck] = Some(keys);
                        ck += 1;
                    }
                });
                if !wire.is_empty() {
                    server_cost.run("server", "read/process", || {
                        server.read_hs(&wire, &mut shared).unwrap()
                    });
                }
                wire.clear();
                server_cost.run("server", "write/keys", || {
                    if let Some(keys) = server.write_hs(&mut wire) {
                        server_keys[sk] = Some(keys);
                        sk += 1;
                    }
                });
                if !wire.is_empty() {
                    client_cost.run("client", "read/process", || {
                        client.read_hs(&wire, &mut shared).unwrap()
                    });
                }
            }
            assert_eq!(client.handshake_kind(), Some(kind));
            assert_eq!(server.handshake_kind(), Some(kind));
            assert!(!client.is_handshaking() && !server.is_handshaking());
            assert_eq!((ck, sk), (2, 2));
            client_cost.run("client", "drop/session-cache-remains", || {
                drop((client, client_keys))
            });
            server_cost.run("server", "drop/session-cache-remains", || {
                drop((server, server_keys))
            });
        }
    }
}
