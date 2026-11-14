//! Descriptor-heavy server hellos, through the real handshake deframer.

use alloc::vec;
use alloc::vec::Vec;

use super::cost::{Charged, Costs, Linear};
use crate::budget::{parse_room, testing::Limit, BudgetHandle, Paid};
use crate::msgs::deframer::buffers::Locator;
use crate::msgs::deframer::handshake::HandshakeDeframer;
use crate::msgs::handshake::{EchConfigPayload, HandshakePayload};
use crate::msgs::message::{InboundPlainMessage, Message, MessagePayload};
use crate::{ContentType, ProtocolVersion};

#[test]
fn ech_retry_descriptor_growth_is_costed() {
    replay_retry_configs(&[0, 1, 4, 5, 8, 9, 16, 17, 32, 33]);
}

#[test]
fn ech_retry_descriptors_costed_through_maximum_handshake() {
    replay_retry_configs(&[8192, 8193, (u16::MAX as usize - 8) / 4]);
}

fn replay_retry_configs(counts: &[usize]) {
    // The body limit excludes the handshake header. EncryptedExtensions
    // has two bytes for extensions, four for ECH, and two for its list.
    const MAX_CONFIGS: usize = (u16::MAX as usize - 8) / 4;
    for &count in counts {
        let padding = if count == MAX_CONFIGS { 3 } else { 0 };
        let mut wire = Vec::with_capacity(12 + 4 * count + padding);
        let body = 8 + 4 * count + padding;
        wire.extend_from_slice(&[8, 0, (body >> 8) as u8, body as u8]);
        wire.extend_from_slice(&((body - 2) as u16).to_be_bytes());
        wire.extend_from_slice(&[0xfe, 0x0d]);
        wire.extend_from_slice(&((body - 6) as u16).to_be_bytes());
        wire.extend_from_slice(&((4 * count + padding) as u16).to_be_bytes());
        wire.resize(12 + 4 * count + padding, 0);
        if padding != 0 {
            wire[12 + 4 * (count - 1) + 3] = padding as u8;
            assert_eq!(body, u16::MAX as usize);
        }
        let mut deframer = HandshakeDeframer::default();
        let locator = Locator::new(&wire);
        for (index, chunk) in wire.chunks(16_384).enumerate() {
            deframer.input_message(
                InboundPlainMessage {
                    typ: ContentType::Handshake,
                    version: ProtocolVersion::TLSv1_3,
                    payload: chunk,
                },
                &locator,
                (index * 16_384) + chunk.len(),
            );
        }
        deframer.coalesce(&mut wire).unwrap();
        assert_eq!(deframer.ready_len(), Some(wire.len()));
        let (message, _) = deframer.iter(&wire).next().unwrap();
        let required = parse_room(crate::common_state::Side::Client, message.payload.len());
        let budget = Limit::new(required);
        let account = Some(BudgetHandle::from_shared(budget.clone()));
        let mut costs = Costs::new("ECH retry configuration descriptor growth");
        costs.step(
            message.payload.len(),
            0,
            Linear {
                num: size_of::<EchConfigPayload>(),
                den: 4,
                fixed: 0,
            },
            || {
                let mut paid = Paid::open(&account);
                assert!(paid.grow_by(required));
                let parsed = Message::try_from(message).unwrap();
                let MessagePayload::Handshake {
                    parsed: handshake, ..
                } = &parsed.payload
                else {
                    panic!("expected handshake");
                };
                let HandshakePayload::EncryptedExtensions(extensions) = &handshake.0 else {
                    panic!("expected encrypted extensions");
                };
                assert_eq!(
                    extensions
                        .encrypted_client_hello_ack
                        .as_ref()
                        .unwrap()
                        .retry_configs
                        .len(),
                    count
                );
                drop(parsed);
                drop(paid);
                Charged::new((), required)
            },
        );
        assert_eq!(budget.used(), 0);
        costs.print();
    }
}

/// A random source that always fails. The test reads `calls` after the
/// run state that owns this source is gone.
#[derive(Debug, Clone)]
struct RefuseRandom {
    calls: crate::sync::Arc<core::sync::atomic::AtomicUsize>,
    expected_live: usize,
}

impl crate::crypto::SecureRandom for RefuseRandom {
    fn fill(&mut self, _bytes: &mut [u8]) -> Result<(), crate::crypto::GetRandomFailed> {
        self.calls
            .fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        assert_eq!(super::alloc::live_now(), self.expected_live as i128);
        Err(crate::crypto::GetRandomFailed)
    }

    fn fork(&self) -> alloc::boxed::Box<dyn crate::crypto::SecureRandom> {
        alloc::boxed::Box::new(self.clone())
    }
}

struct ConstructorRoom {
    used: core::sync::atomic::AtomicUsize,
    limit: usize,
}

impl crate::budget::BufferBudget for ConstructorRoom {
    fn take(&self, bytes: usize) -> bool {
        use core::sync::atomic::Ordering;
        let used = self.used.load(Ordering::Relaxed);
        if bytes > self.limit - used {
            return false;
        }
        self.used.store(used + bytes, Ordering::Relaxed);
        true
    }

    fn give_back(&self, bytes: usize) {
        // The first entropy operation fails before any protocol state is
        // allocated. Every refund must therefore follow the ALPN frees,
        // even while unused state room would hide an early ALPN refund.
        assert_eq!(super::alloc::live_now(), 0);
        self.used
            .fetch_sub(bytes, core::sync::atomic::Ordering::Relaxed);
    }
}

#[test]
fn client_alpn_admission_precedes_clone_and_entropy_failure_frees_first() {
    replay_alpn_constructor(vec![vec![1; 255], vec![2; 255]]);
}

fn alpn_config(protocols: Vec<Vec<u8>>) -> crate::ClientConfig {
    let provider = crate::crypto::ring::default_provider();
    let mut config = crate::ClientConfig::builder_with_provider(crate::sync::Arc::new(provider))
        .with_protocol_versions(&[&crate::version::TLS12])
        .unwrap()
        .with_root_certificates(crate::RootCertStore::empty())
        .with_no_client_auth();
    config.alpn_protocols = protocols;
    config
}

fn replay_alpn_constructor(protocols: Vec<Vec<u8>>) {
    use crate::sync::Arc;
    use core::sync::atomic::{AtomicUsize, Ordering};

    let alpn = protocols.len() * size_of::<crate::msgs::handshake::ProtocolName>()
        + protocols.iter().map(Vec::len).sum::<usize>();
    let calls = Arc::new(AtomicUsize::new(0));
    let config = Arc::new(alpn_config(protocols));
    for buffered in [false, true] {
        for fits in [false, true] {
            let limit = if fits {
                alpn + crate::budget::CLIENT_STATE_BYTES
            } else {
                alpn - 1
            };
            let room = Arc::new(ConstructorRoom {
                used: AtomicUsize::new(0),
                limit,
            });
            let handle = BudgetHandle::from_shared(room.clone());
            calls.store(0, Ordering::Relaxed);
            let mut shared = crate::RunState::new(
                alloc::boxed::Box::new(RefuseRandom {
                    calls: calls.clone(),
                    expected_live: alpn,
                }),
                pki_types::UnixTime::since_unix_epoch(core::time::Duration::from_secs(0)),
            );
            let mut costs = Costs::new("client ALPN admission and entropy failure");
            costs.step(
                0,
                0,
                Linear {
                    num: 0,
                    den: 1,
                    fixed: 0,
                },
                || {
                    let name = pki_types::ServerName::try_from("example.com").unwrap();
                    let error = if buffered {
                        crate::ClientConnection::with_budget(
                            config.clone(),
                            name,
                            handle.clone(),
                            &mut shared,
                        )
                        .err()
                    } else {
                        crate::client::UnbufferedClientConnection::with_budget(
                            config.clone(),
                            name,
                            handle.clone(),
                            &mut shared,
                        )
                        .err()
                    };
                    if fits {
                        assert!(matches!(error, Some(crate::Error::FailedToGetRandomBytes)));
                        assert_eq!(calls.load(Ordering::Relaxed), 1);
                    } else {
                        assert!(matches!(error, Some(crate::Error::BudgetExhausted)));
                        assert_eq!(calls.load(Ordering::Relaxed), 0);
                    }
                    assert_eq!(room.used.load(Ordering::Relaxed), 0);
                    Charged::new((), if fits { limit } else { 0 })
                },
            );
            costs.print();
        }
    }
}

#[test]
fn client_alpn_lists_reach_the_handshake_limit_with_exact_clone_payment() {
    use crate::msgs::codec::Reader;
    use crate::msgs::deframer::handshake::MAX_HANDSHAKE_SIZE;
    use crate::msgs::message::OutboundOpaqueMessage;
    use crate::sync::Arc;

    fn emit(protocols: Vec<Vec<u8>>) -> Vec<u8> {
        let mut shared = crate::run_state::test_state();
        let config = Arc::new(alpn_config(protocols));
        let mut connection = crate::ClientConnection::new(
            config,
            pki_types::ServerName::try_from("example.com").unwrap(),
            &mut shared,
        )
        .unwrap();
        let mut records = Vec::new();
        connection.write_tls(&mut records).unwrap();
        let mut reader = Reader::init(&records);
        let mut wire = Vec::new();
        while reader.any_left() {
            let record = OutboundOpaqueMessage::read(&mut reader)
                .unwrap()
                .into_plain_message();
            assert_eq!(record.typ, ContentType::Handshake);
            wire.extend_from_slice(record.payload.bytes());
        }
        wire
    }

    // Adding ALPN introduces its four-byte extension header and two-byte
    // list length. Every protocol contributes one length byte and its bytes.
    // Derive the remaining space from this configuration's actual hello so
    // all other extension and handshake framing is included.
    let fixed_body = emit(Vec::new()).len() - 4;
    let list_bytes = MAX_HANDSHAKE_SIZE - fixed_body - 4 - 2;
    for longest in [false, true] {
        let mut protocols = Vec::new();
        let mut remaining = list_bytes;
        while remaining != 0 {
            assert!(remaining >= 2);
            let mut len = if longest {
                (remaining - 1).min(u8::MAX as usize)
            } else {
                1
            };
            if remaining - len - 1 == 1 {
                if longest {
                    len -= 1;
                } else {
                    len += 1;
                }
            }
            protocols.push(vec![0x61; len]);
            remaining -= len + 1;
        }
        let mut wire = emit(protocols.clone());
        assert_eq!(wire.len() - 4, MAX_HANDSHAKE_SIZE);
        let locator = Locator::new(&wire);
        let mut deframer = HandshakeDeframer::default();
        for (index, chunk) in wire.chunks(16_384).enumerate() {
            deframer.input_message(
                InboundPlainMessage {
                    typ: ContentType::Handshake,
                    version: ProtocolVersion::TLSv1_2,
                    payload: chunk,
                },
                &locator,
                index * 16_384 + chunk.len(),
            );
        }
        deframer.coalesce(&mut wire).unwrap();
        assert_eq!(deframer.ready_len(), Some(wire.len()));
        let (message, _) = deframer.iter(&wire).next().unwrap();
        let parsed = Message::try_from(message).unwrap();
        let MessagePayload::Handshake {
            parsed: handshake, ..
        } = parsed.payload
        else {
            panic!("expected a parsed client hello");
        };
        let HandshakePayload::ClientHello(hello) = handshake.0 else {
            panic!("expected a parsed client hello");
        };
        let names = hello.protocols.as_ref().unwrap();
        assert_eq!(names.len(), protocols.len());
        assert!(names
            .iter()
            .zip(&protocols)
            .all(|(name, expected)| name.as_ref() == expected));
        replay_alpn_constructor(protocols);
    }
}

#[test]
fn retained_ech_copy_costed_at_extension_payload_limit() {
    use crate::budget::crypto::CryptoRoom;
    use crate::msgs::base::PayloadU16;
    use crate::msgs::enums::{HpkeAead, HpkeKdf};
    use crate::msgs::handshake::{
        EncryptedClientHello, EncryptedClientHelloOuter, HpkeSymmetricCipherSuite,
    };

    // The ECH outer extension has one type byte, four suite bytes, one
    // config id and two two-byte payload lengths, apart from its bytes.
    const PREFIX: usize = 1 + 4 + 1 + 2 + 2;
    const ENC: usize = 32;
    for payload in [1, 255, u16::MAX as usize - PREFIX - ENC] {
        let original = EncryptedClientHello::Outer(EncryptedClientHelloOuter {
            cipher_suite: HpkeSymmetricCipherSuite {
                kdf_id: HpkeKdf::Unknown(7),
                aead_id: HpkeAead::Unknown(7),
            },
            config_id: 1,
            enc: PayloadU16::new(vec![3; ENC]),
            payload: PayloadU16::new(vec![9; payload]),
        });
        let bytes = ENC + payload;
        for fits in [false, true] {
            let budget = Limit::new(bytes);
            let mut costs = Costs::new("retained ECH extension copy");
            costs.step(
                bytes,
                0,
                Linear {
                    num: 0,
                    den: 1,
                    fixed: 0,
                },
                || {
                    let mut room = CryptoRoom::new(Some(BudgetHandle::from_shared(budget.clone())));
                    assert!(room.reserve(bytes - usize::from(!fits)));
                    let copy = original.clone_paid(&mut room);
                    if fits {
                        let copy = copy.unwrap();
                        room.release();
                        assert_eq!(budget.used(), bytes);
                        drop(copy);
                    } else {
                        assert!(matches!(copy, Err(crate::Error::InvalidCryptoBudget)));
                        room.release();
                    }
                    assert_eq!(budget.used(), 0);
                    Charged::new((), bytes - usize::from(!fits))
                },
            );
            costs.print();
        }
    }
}

#[derive(Debug)]
struct ChangingVerifier {
    inner: crate::budget::tests::TrustAnything,
    mode: u8,
    scheme_calls: core::sync::atomic::AtomicUsize,
    authority_calls: core::sync::atomic::AtomicUsize,
    first_authorities: Vec<crate::DistinguishedName>,
    next_authorities: Vec<crate::DistinguishedName>,
}

impl crate::client::danger::ServerCertVerifier for ChangingVerifier {
    fn verify_server_cert(
        &self,
        end: &pki_types::CertificateDer<'_>,
        intermediates: &[pki_types::CertificateDer<'_>],
        name: &pki_types::ServerName<'_>,
        ocsp: &[u8],
        now: pki_types::UnixTime,
    ) -> Result<crate::client::danger::ServerCertVerified, crate::Error> {
        self.inner
            .verify_server_cert(end, intermediates, name, ocsp, now)
    }

    fn verify_tls12_signature(
        &self,
        message: &[u8],
        cert: &pki_types::CertificateDer<'_>,
        signature: &crate::DigitallySignedStruct,
    ) -> Result<crate::client::danger::HandshakeSignatureValid, crate::Error> {
        self.inner.verify_tls12_signature(message, cert, signature)
    }

    fn verify_tls13_signature(
        &self,
        message: &[u8],
        cert: &pki_types::CertificateDer<'_>,
        signature: &crate::DigitallySignedStruct,
    ) -> Result<crate::client::danger::HandshakeSignatureValid, crate::Error> {
        self.inner.verify_tls13_signature(message, cert, signature)
    }

    fn supported_verify_schemes(&self) -> &[crate::SignatureScheme] {
        let call = self
            .scheme_calls
            .fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        if self.mode == 0 && call != 0 {
            &[
                crate::SignatureScheme::ECDSA_NISTP256_SHA256,
                crate::SignatureScheme::ECDSA_NISTP384_SHA384,
            ]
        } else {
            &[crate::SignatureScheme::ECDSA_NISTP256_SHA256]
        }
    }

    fn root_hint_subjects(&self) -> Option<&[crate::DistinguishedName]> {
        let call = self
            .authority_calls
            .fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        Some(if call == 0 {
            &self.first_authorities
        } else {
            &self.next_authorities
        })
    }
}

#[test]
fn verifier_list_growth_cannot_consume_other_operation_room() {
    let mut shared = crate::run_state::test_state();
    use crate::sync::Arc;
    use core::sync::atomic::{AtomicUsize, Ordering};

    for mode in 0..3 {
        let (first_authorities, next_authorities) = match mode {
            0 => (Vec::new(), Vec::new()),
            // Same aggregate bytes, but an additional descriptor.
            1 => (
                vec![vec![1, 2].into()],
                vec![vec![1].into(), vec![2].into()],
            ),
            // Same descriptor count, but an additional payload byte.
            _ => (vec![vec![1].into()], vec![vec![1, 2].into()]),
        };
        let verifier = Arc::new(ChangingVerifier {
            inner: crate::budget::tests::TrustAnything::default(),
            mode,
            scheme_calls: AtomicUsize::new(0),
            authority_calls: AtomicUsize::new(0),
            first_authorities,
            next_authorities,
        });
        let config = crate::ClientConfig::builder_with_provider(Arc::new(
            crate::crypto::ring::default_provider(),
        ))
        .with_protocol_versions(&[&crate::version::TLS13])
        .unwrap()
        .dangerous()
        .with_custom_certificate_verifier(verifier.clone())
        .with_no_client_auth();
        verifier.scheme_calls.store(0, Ordering::Relaxed);
        verifier.authority_calls.store(0, Ordering::Relaxed);
        // Plenty of unrelated room remains. Only the explicit declaration
        // check can reject growth by one small descriptor or payload byte.
        let budget = Limit::new(1 << 24);
        let result = crate::ClientConnection::with_budget(
            Arc::new(config),
            pki_types::ServerName::try_from("example.com").unwrap(),
            BudgetHandle::from_shared(budget.clone()),
            &mut shared,
        );
        assert!(matches!(result, Err(crate::Error::InvalidCryptoBudget)));
        assert_eq!(verifier.scheme_calls.load(Ordering::Relaxed), 2);
        assert_eq!(verifier.authority_calls.load(Ordering::Relaxed), 2);
        assert_eq!(budget.used(), 0);
    }
}
