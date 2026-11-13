//! What a handshake keeps of its messages, transcripts and encodings,
//! replayed on real connections whose budgets check, at every charge and
//! refund, that what the connection holds is already paid.

use ::alloc::vec;
use ::alloc::vec::Vec;
use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use pki_types::pem::PemObject;
use pki_types::{CertificateDer, PrivateKeyDer, ServerName, UnixTime};

use super::alloc;
use super::cost::{Charged, Costs, Linear};
use crate::budget::testing::Limit;
use crate::budget::tests::TrustAnything;
use crate::budget::{BudgetHandle, BufferBudget};
use crate::client::danger::HandshakeSignatureValid;
use crate::client::Resumption;
use crate::common_state::{CommonState, Side};
use crate::crypto::ring::default_provider;
use crate::msgs::codec::Reader;
use crate::msgs::handshake::{HandshakeMessagePayload, HandshakePayload};
use crate::server::danger::{ClientCertVerified, ClientCertVerifier};
use crate::sync::Arc;
use crate::{
    ClientConfig, ClientConnection, DigitallySignedStruct, DistinguishedName, Error,
    ProtocolVersion, ServerConfig, ServerConnection, SignatureScheme, SupportedProtocolVersion,
};

/// A budget that checks, at every charge, that what the session holds is
/// paid already, and at every refund, that it still is.
pub(super) struct Checked {
    pub(super) room: Arc<Limit>,
    /// What the session held when the running step began.
    before: AtomicUsize,
    /// A step is running: its allocations are counted.
    measuring: AtomicBool,
}

impl Checked {
    pub(super) fn new(limit: usize) -> Arc<Self> {
        Arc::new(Self {
            room: Limit::new(limit),
            before: AtomicUsize::new(0),
            measuring: AtomicBool::new(false),
        })
    }

    /// Asserts that what the session holds is within what is paid.
    fn check(&self, when: &str) {
        if !self.measuring.load(Ordering::Relaxed) {
            return;
        }
        let live = self.before.load(Ordering::Relaxed) as i128 + alloc::live_now();
        let used = self.room.used();
        assert!(
            live <= used as i128,
            "{live} bytes live {when}, {used} paid"
        );
    }

    /// Runs a step of `costs`, starting the live count where the session is.
    pub(super) fn step<T>(
        &self,
        costs: &mut Costs,
        input: usize,
        linear: Linear,
        f: impl FnOnce() -> T,
    ) -> T {
        self.before.store(costs.live(), Ordering::Relaxed);
        self.room.reset_most();
        costs.step(input, 0, linear, || {
            self.measuring.store(true, Ordering::Relaxed);
            let value = f();
            self.check("at the end of a step");
            self.measuring.store(false, Ordering::Relaxed);
            Charged::new(value, self.room.most())
        })
    }
}

impl BufferBudget for Checked {
    fn take(&self, bytes: usize) -> bool {
        self.check("before a charge");
        self.room.take(bytes)
    }

    fn give_back(&self, bytes: usize) {
        self.room.give_back(bytes);
        self.check("after a refund");
    }
}

/// What a handshake step asks of the allocator, besides what the budget
/// charged during it: the records it reads joined in its read buffer
/// (`JOINING`), and every other allocation admitted before it is made, so
/// the charged bytes are the rest. A container replacing itself is paid
/// both allocations while both live, so the charge covers the copy too.
pub(super) const STEP: Linear = super::JOINING;

/// Accepts any client certificate: these replays are about storage.
#[derive(Debug)]
pub(super) struct AnyClient(pub(super) Vec<SignatureScheme>);

impl ClientCertVerifier for AnyClient {
    fn root_hint_subjects(&self) -> &[DistinguishedName] {
        &[]
    }

    fn verify_client_cert(
        &self,
        _: &CertificateDer<'_>,
        _: &[CertificateDer<'_>],
        _: UnixTime,
    ) -> Result<ClientCertVerified, Error> {
        Ok(ClientCertVerified::assertion())
    }

    fn verify_tls12_signature(
        &self,
        _: &[u8],
        _: &CertificateDer<'_>,
        _: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, Error> {
        Ok(HandshakeSignatureValid::assertion())
    }

    fn verify_tls13_signature(
        &self,
        _: &[u8],
        _: &CertificateDer<'_>,
        _: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, Error> {
        Ok(HandshakeSignatureValid::assertion())
    }

    fn supported_verify_schemes(&self) -> &[SignatureScheme] {
        &self.0
    }
}

pub(super) fn key() -> PrivateKeyDer<'static> {
    PrivateKeyDer::from_pem_reader(&mut &include_bytes!("../../../test-ca/rsa-2048/end.key")[..])
        .unwrap()
}

/// A client and server that authenticate with `server_chain` and
/// `client_chain`, keep no sessions, and trust whatever the other presents.
fn configs(
    version: &'static SupportedProtocolVersion,
    server_chain: Vec<CertificateDer<'static>>,
    client_chain: Vec<CertificateDer<'static>>,
) -> (Arc<ClientConfig>, Arc<ServerConfig>) {
    let schemes = default_provider()
        .signature_verification_algorithms
        .supported_schemes();
    let mut server = ServerConfig::builder_with_provider(Arc::new(default_provider()))
        .with_protocol_versions(&[version])
        .unwrap()
        .with_client_cert_verifier(Arc::new(AnyClient(schemes)))
        .with_single_cert(server_chain, key())
        .unwrap();
    server.send_tls13_tickets = 0;
    let mut client = ClientConfig::builder_with_provider(Arc::new(default_provider()))
        .with_protocol_versions(&[version])
        .unwrap()
        .dangerous()
        .with_custom_certificate_verifier(Arc::new(TrustAnything::default()))
        .with_client_auth_cert(client_chain, key())
        .unwrap();
    client.resumption = Resumption::disabled();
    (Arc::new(client), Arc::new(server))
}

/// Runs a whole handshake, each endpoint's every call a costed step on
/// its own checked budget, and returns the connections.
fn handshake(
    client_config: &Arc<ClientConfig>,
    server_config: &Arc<ServerConfig>,
    session: &str,
) -> (ClientConnection, ServerConnection) {
    handshake_checking(client_config, server_config, session, true)
}

/// [`handshake`], checking the server only if `check_server`.
fn handshake_checking(
    client_config: &Arc<ClientConfig>,
    server_config: &Arc<ServerConfig>,
    session: &str,
    check_server: bool,
) -> (ClientConnection, ServerConnection) {
    let mut shared = crate::run_state::test_state_without_sessions();
    let client_budget = Checked::new(1 << 30);
    let server_budget = Checked::new(1 << 30);
    let mut client_costs = Costs::new(alloc_name(session, "client"));
    let mut server_costs = Costs::new(alloc_name(session, "server"));
    let mut client = client_budget.step(&mut client_costs, 0, STEP, || {
        ClientConnection::with_budget(
            client_config.clone(),
            ServerName::try_from("testserver.com").unwrap(),
            BudgetHandle::from_shared(client_budget.clone()),
            &mut shared,
        )
        .unwrap()
    });
    let server_step = |costs: &mut Costs, input: usize, f: &mut dyn FnMut()| match check_server {
        true => server_budget.step(costs, input, STEP, f),
        false => f(),
    };
    let mut server = None;
    server_step(&mut server_costs, 0, &mut || {
        server = Some(
            ServerConnection::with_budget(
                server_config.clone(),
                BudgetHandle::from_shared(server_budget.clone()),
                &mut shared,
            )
            .unwrap(),
        );
    });
    let mut server = server.unwrap();
    let mut wire = Vec::with_capacity(1 << 20);
    for _ in 0..16 {
        wire.clear();
        client_budget.step(&mut client_costs, 0, STEP, || {
            while client.wants_write() {
                client.write_tls(&mut wire).unwrap();
            }
        });
        let sent = wire.len();
        server_step(&mut server_costs, sent, &mut || {
            let mut rest = &wire[..];
            while !rest.is_empty() {
                assert!(server.read_tls(&mut rest).unwrap() > 0);
                server.process_new_packets(&mut shared).unwrap();
            }
        });
        wire.clear();
        server_step(&mut server_costs, 0, &mut || {
            while server.wants_write() {
                server.write_tls(&mut wire).unwrap();
            }
        });
        let sent = wire.len();
        client_budget.step(&mut client_costs, sent, STEP, || {
            let mut rest = &wire[..];
            while !rest.is_empty() {
                assert!(client.read_tls(&mut rest).unwrap() > 0);
                client.process_new_packets(&mut shared).unwrap();
            }
        });
        if !client.is_handshaking()
            && !server.is_handshaking()
            && !client.wants_write()
            && !server.wants_write()
        {
            break;
        }
    }
    assert!(!client.is_handshaking() && !server.is_handshaking());
    client_costs.print();
    if check_server {
        server_costs.print();
    }
    (client, server)
}

fn alloc_name(session: &str, side: &str) -> ::alloc::string::String {
    ::alloc::format!("{session}, {side}")
}

/// Every allocation of a mutually authenticated handshake, on both ends,
/// in TLS 1.2 (whose client authentication signs the transcript's bytes)
/// and TLS 1.3, is paid before it is made and until it is freed: peer
/// chains, transcripts, encodings and the rest.
#[test]
fn authenticated_handshakes_hold_only_what_they_paid_for() {
    for version in [&crate::version::TLS12, &crate::version::TLS13] {
        // The client's chain is larger than a handshake message's own
        // room: its flight and its transcript grow by it.
        let mut client_chain = crate::budget::tests::server_chain();
        client_chain.push(CertificateDer::from(vec![0; 20_000]));
        let (client_config, server_config) =
            configs(version, crate::budget::tests::server_chain(), client_chain);
        let (client, server) = handshake(
            &client_config,
            &server_config,
            &::alloc::format!("{version:?} mutual authentication"),
        );
        assert_eq!(
            client.peer_certificates().map(<[_]>::len),
            Some(2),
            "the server's chain"
        );
        assert_eq!(
            server.peer_certificates().map(<[_]>::len),
            Some(3),
            "the client's chain"
        );
    }
}

/// A TLS 1.2 Certificate message of empty entries, the most the deframer
/// takes: the copy of its chain keeps every byte its keep room admitted.
/// The message waits whole while the budget has a byte too few.
#[test]
fn a_chain_of_empty_entries_reaches_its_keep_room() {
    // Type, length, list length, then each entry's 24-bit length of zero.
    let entries = (u16::MAX as usize - 3) / 3;
    let body = 3 + 3 * entries;
    let mut message = vec![11];
    message.extend_from_slice(&u32::try_from(body).unwrap().to_be_bytes()[1..]);
    message.extend_from_slice(&u32::try_from(3 * entries).unwrap().to_be_bytes()[1..]);
    message.resize(4 + body, 0);
    let (parse, keep) = crate::budget::keep::message_room(Side::Client, &message);
    let room = parse + keep;

    let budget = Checked::new(room - 1);
    let mut costs = Costs::new("a certificate message of empty entries");
    let mut common = budget.step(&mut costs, 0, STEP, || {
        let mut common = CommonState::new(Side::Client);
        common.pay_from(Some(BudgetHandle::from_shared(budget.clone())));
        assert!(!common.reserve_message(&message));
        assert!(common.wants_budget());
        common.release_parse();
        assert_eq!(budget.room.used(), 0);
        common
    });
    budget.room.set_limit(room);
    let chain = budget.step(&mut costs, message.len(), STEP, || {
        assert!(common.reserve_message(&message));
        let parsed = HandshakeMessagePayload::read_version(
            &mut Reader::init(&message),
            ProtocolVersion::TLSv1_2,
        )
        .unwrap();
        let HandshakePayload::Certificate(chain) = &parsed.0 else {
            panic!("a Certificate message");
        };
        assert_eq!(chain.len(), entries);
        let kept = common.keep_chain(chain.iter()).unwrap();
        assert_eq!(common.keep_left(), 0, "the copy used the whole keep room");
        drop(parsed);
        common.release_parse();
        assert_eq!(budget.room.used(), keep);
        kept
    });
    budget.step(&mut costs, 0, STEP, || drop((chain, common)));
    assert_eq!(budget.room.used(), 0);
    costs.print();
}

/// Certificate compression that drops trailing zero bytes: the client
/// decompresses into storage of the declared length, zero-filled past
/// what was sent, so a small message declares the most there is.
#[derive(Debug)]
struct Truncated;

impl crate::compress::CertCompressor for Truncated {
    fn compress(
        &self,
        mut input: Vec<u8>,
        _: crate::compress::CompressionLevel,
    ) -> Result<Vec<u8>, crate::compress::CompressionFailed> {
        let kept = input
            .iter()
            .rposition(|byte| *byte != 0)
            .map_or(0, |at| at + 1);
        input.truncate(kept);
        Ok(input)
    }

    fn algorithm(&self) -> crate::enums::CertificateCompressionAlgorithm {
        crate::enums::CertificateCompressionAlgorithm::Zlib
    }
}

impl crate::compress::CertDecompressor for Truncated {
    fn decompress(
        &self,
        input: &[u8],
        output: &mut [u8],
    ) -> Result<(), crate::compress::DecompressionFailed> {
        if input.len() > output.len() {
            return Err(crate::compress::DecompressionFailed);
        }
        let (sent, rest) = output.split_at_mut(input.len());
        sent.copy_from_slice(input);
        rest.fill(0);
        Ok(())
    }

    fn algorithm(&self) -> crate::enums::CertificateCompressionAlgorithm {
        crate::enums::CertificateCompressionAlgorithm::Zlib
    }
}

static TRUNCATED: Truncated = Truncated;

/// A server chain padded so its TLS 1.3 Certificate message body is
/// `body` bytes: the test chain, then one certificate of zeros.
fn padded_chain(body: usize) -> Vec<CertificateDer<'static>> {
    let mut chain = crate::budget::tests::server_chain();
    // The context's length, the list's length, and each entry's length
    // and empty extensions.
    let used = 1
        + 3
        + chain
            .iter()
            .map(|cert| 3 + cert.as_ref().len() + 2)
            .sum::<usize>();
    chain.push(CertificateDer::from(vec![0; body - used - 5]));
    chain
}

/// A CompressedCertificate declaring a TLS 1.3 certificate message of
/// empty entries, the largest a client decompresses: the decompressed
/// message and the chain copied out of it use the whole keep room; one
/// byte short, the message waits.
#[test]
fn a_compressed_chain_of_empty_entries_reaches_its_keep_room() {
    // Context length, list length, then entries of a 24-bit length and an
    // extensions length, as many as fit the certificate limit.
    let limit = crate::msgs::handshake::CERTIFICATE_MAX_SIZE_LIMIT;
    let entries = (limit - 4) / 5;
    let declared = 4 + 5 * entries;
    let mut decompressed = vec![0];
    decompressed.extend_from_slice(&u32::try_from(5 * entries).unwrap().to_be_bytes()[1..]);
    decompressed.resize(declared, 0);
    let sent = crate::compress::CertCompressor::compress(
        &TRUNCATED,
        decompressed,
        crate::compress::CompressionLevel::Interactive,
    )
    .unwrap();
    let mut body = Vec::from(1u16.to_be_bytes());
    body.extend_from_slice(&u32::try_from(declared).unwrap().to_be_bytes()[1..]);
    body.extend_from_slice(&u32::try_from(sent.len()).unwrap().to_be_bytes()[1..]);
    body.extend_from_slice(&sent);
    let mut message = vec![25];
    message.extend_from_slice(&u32::try_from(body.len()).unwrap().to_be_bytes()[1..]);
    message.extend_from_slice(&body);
    let (parse, keep) = crate::budget::keep::message_room(Side::Client, &message);

    let budget = Checked::new(parse + keep - 1);
    let mut costs = Costs::new("a compressed certificate message of empty entries");
    let mut common = budget.step(&mut costs, 0, STEP, || {
        let mut common = CommonState::new(Side::Client);
        common.pay_from(Some(BudgetHandle::from_shared(budget.clone())));
        assert!(!common.reserve_message(&message));
        assert!(common.wants_budget());
        common.release_parse();
        assert_eq!(budget.room.used(), 0);
        common
    });
    budget.room.set_limit(parse + keep);
    let chain = budget.step(&mut costs, message.len(), STEP, || {
        assert!(common.reserve_message(&message));
        let parsed = HandshakeMessagePayload::read_version(
            &mut Reader::init(&message),
            ProtocolVersion::TLSv1_3,
        )
        .unwrap();
        let HandshakePayload::CompressedCertificate(compressed) = &parsed.0 else {
            panic!("a CompressedCertificate message");
        };
        let decompressed = common
            .decompress_certificate(&[&TRUNCATED], compressed)
            .unwrap();
        let payload =
            <crate::msgs::handshake::CertificatePayloadTls13<'_> as crate::msgs::codec::Codec<
                '_,
            >>::read_bytes(&decompressed)
            .unwrap();
        assert_eq!(payload.entries.len(), entries);
        let kept = common
            .keep_chain(payload.entries.iter().map(|entry| &entry.cert))
            .unwrap();
        assert_eq!(
            common.keep_left(),
            0,
            "the buffer and copy used the whole keep room"
        );
        drop(payload);
        drop(decompressed);
        drop(parsed);
        common.release_parse();
        kept
    });
    budget.step(&mut costs, 0, STEP, || drop((chain, common)));
    assert_eq!(budget.room.used(), 0);
    costs.print();
}

/// A TLS 1.3 client receives the server's chain compressed, declaring
/// the largest certificate message a client decompresses: the
/// decompressed message, its parse and the chain copied out of it are all
/// paid before they are made. The server's own compression (the config's
/// cache) is outside this replay.
#[test]
fn a_compressed_chain_at_its_largest_is_paid_before_decompression() {
    let declared = crate::msgs::handshake::CERTIFICATE_MAX_SIZE_LIMIT;
    let (client_config, server_config) = configs(
        &crate::version::TLS13,
        padded_chain(declared),
        crate::budget::tests::server_chain(),
    );
    let mut client_config = (*client_config).clone();
    client_config.cert_decompressors = vec![&TRUNCATED];
    let mut server_config = (*server_config).clone();
    server_config.cert_compressors = vec![&TRUNCATED];
    let (client, _) = handshake_checking(
        &Arc::new(client_config),
        &Arc::new(server_config),
        "TLS 1.3, a compressed chain declaring 64 KiB",
        false,
    );
    let received: usize = client
        .peer_certificates()
        .unwrap()
        .iter()
        .map(|cert| 3 + cert.as_ref().len() + 2)
        .sum();
    assert_eq!(
        1 + 3 + received,
        declared,
        "the declared length was reached"
    );
}

/// A client authenticating with a chain larger than a message's own room
/// waits for room before each message, however little its budget has
/// when the handshake starts or after each step, and never fails for
/// memory: once it has
/// chosen its chain, the room charged before later messages covers the
/// flight and transcript that carry it.
#[test]
fn a_client_with_a_large_chain_never_fails_its_handshake_for_memory() {
    const STEP: usize = 1 << 10;
    let mut client_chain = crate::budget::tests::server_chain();
    client_chain.push(CertificateDer::from(vec![0; 20_000]));
    for version in [&crate::version::TLS12, &crate::version::TLS13] {
        let (client_config, server_config) = configs(
            version,
            crate::budget::tests::server_chain(),
            client_chain.clone(),
        );
        // Small records, read one at a time, so the step that takes the
        // server's Finished, after which the client sends its chain, is
        // not paid for by room an earlier message in the same call freed.
        let mut server_config = (*server_config).clone();
        server_config.max_fragment_size = Some(512);
        let server_config = Arc::new(server_config);
        for start in (0..64 << 10).step_by(4 << 10) {
            let mut shared = crate::run_state::test_state_without_sessions();
            let limit = Limit::new(start);
            let mut room = start;
            let mut client = loop {
                match ClientConnection::with_budget(
                    client_config.clone(),
                    ServerName::try_from("testserver.com").unwrap(),
                    BudgetHandle::from_shared(limit.clone()),
                    &mut shared,
                ) {
                    Ok(client) => break client,
                    Err(Error::BudgetExhausted) => {
                        assert_eq!(limit.used(), 0, "refused construction retained a charge");
                        room += STEP;
                        limit.set_limit(room);
                    }
                    Err(error) => panic!("{version:?} from {start}: {error}"),
                }
            };
            let mut server = ServerConnection::new(server_config.clone(), &mut shared).unwrap();
            let mut wire = Vec::new();
            for _ in 0..10_000 {
                while server.wants_write() {
                    server.write_tls(&mut wire).unwrap();
                }
                let mut moved = false;
                if !wire.is_empty() {
                    let mut rest = &wire[..];
                    match client.read_tls(&mut rest) {
                        Ok(read) => {
                            moved |= read > 0;
                            wire.drain(..read);
                        }
                        // No room to read, or a record waits behind a
                        // message whose room the budget refused.
                        Err(error) => assert!(
                            error.kind() == std::io::ErrorKind::OutOfMemory
                                || client.wants_budget(),
                            "{error}"
                        ),
                    }
                }
                if let Err(error) = client.process_new_packets(&mut shared) {
                    panic!("{version:?} from {start} bytes: {error}");
                }
                let mut sent = Vec::new();
                while client.wants_write() {
                    client.write_tls(&mut sent).unwrap();
                    moved = true;
                }
                let mut rest = &sent[..];
                while !rest.is_empty() {
                    server.read_tls(&mut rest).unwrap();
                    server.process_new_packets(&mut shared).unwrap();
                }
                if !client.is_handshaking() && !server.is_handshaking() && wire.is_empty() {
                    break;
                }
                // Each step gets no more than it waits for: what other
                // connections freed, a little at a time.
                room = match moved {
                    true => limit.used(),
                    false => room + STEP,
                };
                limit.set_limit(room);
            }
            assert!(!client.is_handshaking(), "{version:?} from {start} bytes");
            assert_eq!(server.peer_certificates().map(<[_]>::len), Some(3));
        }
    }
}
