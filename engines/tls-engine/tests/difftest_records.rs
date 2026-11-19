//! Differential checks of TLS records against rustls and the tlsfuzzer scenarios.

use fictionet_core::{Piece, Source, Time, byte_stream::octets::Octets};
use fictionet_engine_tls::control::{Connection, Output, Progress, Side};
use fictionet_engine_tls::delivery::{ContentStep, Receive, Received};
use fictionet_engine_tls::exporter::Exporters;
use fictionet_engine_tls::handshake::{Epoch, Receiver};
use fictionet_engine_tls::read::{EarlyReception, Read, ReadKey};
use fictionet_engine_tls::record::{
    Aead, AlertRecord, HEADER, NONCE, Traffic, UsageLimit, WriteKey, nonce,
};
use fictionet_engine_tls::tickets::{Lifetime, Tickets};
use fictionet_engine_tls::transport::{Effect, ReadState, Session, Transport};
use fictionet_engine_tls::write::{EarlyWrite, Write};
use rustls::crypto::cipher::{InboundOpaqueMessage, Iv, OutboundChunks, OutboundPlainMessage};
use rustls::{ContentType, ProtocolVersion};

#[path = "../benches/support/aead.rs"]
mod aead;

use aead::{KEY, peer_keys};
const IV: [u8; NONCE] = [0x9a; NONCE];

fn traffic() -> Traffic<aead::RustCrypto> {
    Traffic::new(aead::RustCrypto::new(&KEY), IV, UsageLimit::SequenceSpace).unwrap()
}

#[test]
fn records_interoperate_at_boundaries_and_across_sequence_octets() {
    // RFC 8446 sections 5.2 through 5.4; rustls ring record implementation.
    let (mut peer_tx, mut peer_rx) = peer_keys();
    let mut tx = traffic();
    let mut rx = traffic();
    for sequence in 0..520 {
        let index = usize::try_from(sequence).unwrap();
        let size = [0, 1, 15, 16, 17, 64, 1460, 16383, 16384][index % 9];
        let payload: Vec<u8> = (0u8..=255)
            .cycle()
            .take(size)
            .map(|i| i.wrapping_mul(17))
            .collect();
        let padding = [0, 1, 15, 255, 16384 - size][index % 5].min(16384 - size);
        let mut wire = vec![0; HEADER + size + padding + 17];
        wire[HEADER..HEADER + size].copy_from_slice(&payload);
        let count = tx.seal(23, &mut wire, size, padding).unwrap();
        assert_eq!(count, wire.len());
        let opened = peer_rx
            .decrypt(
                InboundOpaqueMessage::new(
                    ContentType::ApplicationData,
                    ProtocolVersion::TLSv1_2,
                    &mut wire[HEADER..],
                ),
                sequence,
            )
            .unwrap();
        assert_eq!(opened.typ, ContentType::ApplicationData);
        assert_eq!(opened.payload, payload);
        let encrypted = peer_tx
            .encrypt(
                OutboundPlainMessage {
                    typ: ContentType::ApplicationData,
                    version: ProtocolVersion::TLSv1_3,
                    payload: OutboundChunks::Single(&payload),
                },
                sequence,
            )
            .unwrap();
        let mut wire = encrypted.encode();
        let opened = rx.open(&mut wire).unwrap();
        assert_eq!((opened.kind, opened.content), (23, size));
        assert_eq!(&wire[HEADER..HEADER + size], payload);
        assert_eq!(tx.next_sequence(), Some(sequence + 1));
        assert_eq!(rx.next_sequence(), Some(sequence + 1));
    }
}

#[test]
fn nonce_padding_and_xor_cover_the_full_sequence_space() {
    // RFC 8446 section 5.3, compared with rustls's independent nonce constructor.
    for sequence in [0, 1, 255, 256, 65535, 65536, 1 << 32, 1 << 63, u64::MAX] {
        let got = nonce(&IV, sequence);
        assert_eq!(
            got,
            rustls::crypto::cipher::Nonce::new(&Iv::from(IV), sequence).0
        );
        assert_eq!(&got[..4], &IV[..4]);
        for i in 0..8 {
            assert_eq!(got[4 + i], IV[4 + i] ^ sequence.to_be_bytes()[i]);
        }
    }
}

type Endpoint = Transport<
    Session<
        Connection<Vec<u8>, Write<aead::RustCrypto, Read<aead::RustCrypto, Receive<()>>>>,
        (),
        0,
    >,
    Output<Received<Vec<u8>>>,
    8,
>;

fn endpoint(protected: bool, hello: bool, finished: bool) -> Endpoint {
    let mut progress = Progress::new(Side::Server);
    progress.client_finished = finished;
    progress.server_finished = protected || finished;
    if hello {
        progress.first_hello = Some(Octets::new(vec![1, 0, 0, 0]));
    }
    Transport::new(
        Session {
            state: Connection {
                progress,
                exporters: Exporters::default(),
                state: Write {
                    key: if protected {
                        WriteKey::Protected(traffic())
                    } else {
                        WriteKey::Plaintext
                    },
                    early: EarlyWrite::Unavailable,
                    canceled: false,
                    state: Read {
                        key: if protected {
                            ReadKey::Protected {
                                epoch: if finished {
                                    Epoch::Application(false)
                                } else {
                                    Epoch::Handshake
                                },
                                traffic: traffic(),
                            }
                        } else {
                            ReadKey::Plaintext
                        },
                        early_key: None,
                        early: EarlyReception::Regular,
                        early_skipped_bytes: 0,
                        early_skip_limit_bytes: 0,
                        state: Receive {
                            receiver: Receiver::new(Vec::new()),
                            read_canceled: false,
                            auth_response_pending: false,
                            early_skip_ended: false,
                            early_received_bytes: 0,
                            early_limit_bytes: 0,
                            handshake: (),
                        },
                    },
                },
            },
            tickets: Tickets::new(),
        },
        0,
    )
    .unwrap()
}

fn receive(endpoint: &mut Endpoint, wire: Vec<u8>) {
    assert!(matches!(
        endpoint.receive_content(Piece::new(wire)),
        ContentStep::Taken
    ));
}

fn failure(endpoint: &mut Endpoint, alert: u8, protected: bool) {
    let mut failed = None;
    let mut alerts = 0;
    while let Some(effect) = endpoint.next() {
        match effect {
            Effect::Protocol(Output::Alert(wire)) => {
                assert_alert(wire, 2, alert, protected);
                alerts += 1;
            }
            Effect::Failed(reason) => {
                assert!(failed.replace(reason).is_none());
            }
            Effect::Protocol(Output::Protocol(Received::Application(_))) => {
                panic!("invalid input delivered application bytes")
            }
            _ => (),
        }
    }
    assert_eq!(failed, Some(alert));
    assert_eq!(alerts, 1);
    assert!(matches!(endpoint.read_state(), ReadState::Failed));
}

fn assert_alert(wire: AlertRecord, level: u8, description: u8, protected: bool) {
    assert_eq!(matches!(wire, AlertRecord::Protected(_)), protected);
    match wire {
        AlertRecord::Plaintext(wire) => assert_eq!(wire, [21, 3, 3, 0, 2, level, description]),
        AlertRecord::Protected(mut wire) => {
            let header = fictionet_engine_tls::record::decode(&wire).unwrap();
            assert_eq!((header.kind, header.version), (23, 0x0303));
            assert_eq!(header.length, wire.len() - HEADER);
            let (_, mut peer) = peer_keys();
            let opened = peer
                .decrypt(
                    InboundOpaqueMessage::new(
                        ContentType::from(header.kind),
                        ProtocolVersion::from(header.version),
                        &mut wire[HEADER..],
                    ),
                    0,
                )
                .unwrap();
            assert_eq!(opened.typ, ContentType::Alert);
            assert_eq!(opened.payload, [level, description]);
        }
    }
}

#[test]
fn ciphertext_header_body_and_tag_corruption_emit_bad_record_mac() {
    // RFC 8446 section 5.2: any decryption failure requires bad_record_mac.
    let mut original = vec![0; HEADER + 64 + 17];
    original[HEADER..HEADER + 64].fill(0x51);
    traffic().seal(23, &mut original, 64, 0).unwrap();
    for index in (1..3).chain(HEADER..original.len()) {
        let mut wire = original.clone();
        wire[index] ^= 1;
        let mut endpoint = endpoint(true, true, true);
        receive(&mut endpoint, wire);
        failure(&mut endpoint, 20, true);
    }
    let mut wrong_sequence = traffic();
    let mut first = original.clone();
    wrong_sequence.open(&mut first).unwrap();
    assert_eq!(
        wrong_sequence.open(&mut original),
        Err(fictionet_engine_tls::record::ProtectError::BadMac)
    );
}

fn protect_raw(inner: &[u8]) -> Vec<u8> {
    let size = inner.len() + 16;
    let mut wire = vec![0; HEADER + size];
    let [high, low] = u16::try_from(size).unwrap().to_be_bytes();
    wire[..HEADER].copy_from_slice(&[23, 3, 3, high, low]);
    wire[HEADER..HEADER + inner.len()].copy_from_slice(inner);
    aead::RustCrypto::new(&KEY).seal(&IV, &mut wire, inner.len());
    wire
}

#[test]
fn authenticated_invalid_inner_plaintexts_have_required_alerts() {
    // RFC 8446 sections 5, 5.2, 5.4 and 6. A valid tag does not validate content.
    for (inner, alert) in [
        (vec![], 10),
        (vec![0; 64], 10),
        (vec![20], 10),
        (vec![1, 20], 10),
        (vec![255], 10),
        (vec![22], 10),
        (vec![1, 21], 50),
        (vec![1, 0, 1, 0, 21], 50),
        (
            {
                let mut inner = vec![7; 16385];
                inner.push(23);
                inner
            },
            22,
        ),
    ] {
        let mut endpoint = endpoint(true, true, true);
        receive(&mut endpoint, protect_raw(&inner));
        failure(&mut endpoint, alert, true);
    }
}

#[test]
fn empty_application_and_maximum_padding_are_accepted() {
    // RFC 8446 sections 5.1 and 5.4 permit empty application data and padding.
    for padding in [0, 1, 16384] {
        let mut inner = vec![0; padding + 1];
        inner[0] = 23;
        let mut endpoint = endpoint(true, true, true);
        receive(&mut endpoint, protect_raw(&inner));
        assert!(
            matches!(endpoint.next(), Some(Effect::Protocol(Output::Protocol(Received::Application(bytes)))) if bytes.is_empty())
        );
        assert!(endpoint.next().is_none());
        assert!(matches!(endpoint.read_state(), ReadState::Open(_)));
    }
}

#[test]
fn padded_empty_alerts_are_rejected_under_handshake_and_application_keys() {
    // tlsfuzzer test-tls13-empty-alert; RFC 8446 section 5.4 requires unexpected_message.
    for finished in [false, true] {
        for padding in [0, 2, 5, 30] {
            let mut inner = vec![0; padding + 1];
            inner[0] = 21;
            let mut endpoint = endpoint(true, true, finished);
            receive(&mut endpoint, protect_raw(&inner));
            failure(&mut endpoint, 10, true);
        }
    }
}

#[test]
fn compatibility_ccs_has_a_window_and_exact_payload() {
    // RFC 8446 section 5 and Appendix D.4. No protected CCS is allowed.
    for (protected, hello, finished) in [
        (false, false, false),
        (false, true, false),
        (true, true, false),
        (true, true, true),
    ] {
        for payload in [vec![], vec![0], vec![1], vec![2], vec![1, 1]] {
            let mut endpoint = endpoint(protected, hello, finished);
            let mut wire = vec![20, 3, 3, 0, u8::try_from(payload.len()).unwrap()];
            wire.extend_from_slice(&payload);
            receive(&mut endpoint, wire);
            if hello && !finished && payload == [1] {
                assert!(endpoint.next().is_none());
                assert!(matches!(endpoint.read_state(), ReadState::Open(_)));
            } else {
                failure(&mut endpoint, 10, protected);
            }
        }
    }
}

#[test]
fn outer_record_limits_and_unexpected_types_emit_the_required_alerts() {
    // RFC 8446 sections 5 and 5.1. Oversized input takes precedence over its type.
    for (protected, kind, size, alert) in [
        (false, 22, 16385, 22),
        (true, 23, 16641, 22),
        (false, 23, 1, 10),
        (true, 22, 1, 10),
        (false, 255, 1, 10),
        (true, 255, 1, 10),
    ] {
        let mut wire = vec![0; HEADER + size];
        let [high, low] = u16::try_from(size).unwrap().to_be_bytes();
        wire[..HEADER].copy_from_slice(&[kind, 3, 3, high, low]);
        let mut endpoint = endpoint(protected, true, false);
        receive(&mut endpoint, wire);
        failure(&mut endpoint, alert, protected);
    }
}

#[test]
fn plaintext_framing_ignores_the_legacy_record_version() {
    // RFC 8446 section 5.1: the engine correctly ignores this field on receipt.
    let mut endpoint = endpoint(false, true, false);
    receive(&mut endpoint, vec![22, 0x7f, 0xff, 0, 2, 1, 0]);
    assert!(endpoint.next().is_none());
    assert!(matches!(endpoint.read_state(), ReadState::Open(_)));
}

#[test]
fn application_data_cannot_interleave_handshake_fragments() {
    // RFC 8446 section 5.1 forbids interleaving even an empty application record.
    let mut endpoint = endpoint(true, true, true);
    let mut tx = traffic();
    for payload in [&[11, 0][..], &[][..]] {
        let kind = if payload.is_empty() { 23 } else { 22 };
        let mut wire = vec![0; HEADER + payload.len() + 17];
        wire[HEADER..HEADER + payload.len()].copy_from_slice(payload);
        tx.seal(kind, &mut wire, payload.len(), 0).unwrap();
        receive(&mut endpoint, wire);
    }
    failure(&mut endpoint, 10, true);
}

#[test]
fn error_alerts_are_fatal_regardless_of_received_level() {
    // RFC 8446 section 6; rustls BoGo SendBogusAlertType scenario.
    for description in [10, 20, 40, 47, 50, 80, 255] {
        for level in [1, 2] {
            let mut endpoint = endpoint(true, true, true);
            receive(&mut endpoint, protect_raw(&[level, description, 21]));
            let mut peer = None;
            let mut failed = false;
            while let Some(effect) = endpoint.next() {
                match effect {
                    Effect::Protocol(Output::Protocol(Received::PeerAlert(code))) => {
                        peer = Some(code);
                    }
                    Effect::Failed(_) => failed = true,
                    Effect::Protocol(Output::Alert(_)) => {
                        panic!("a peer error alert must not elicit an alert")
                    }
                    _ => (),
                }
            }
            assert_eq!(peer, Some(description));
            assert!(failed);
            assert!(matches!(endpoint.read_state(), ReadState::Failed));
        }
    }
}

#[test]
fn close_notify_closes_only_the_read_half_and_discards_later_data() {
    // RFC 8446 section 6.1, including the fatal-level closure interpretation.
    for level in [1, 2] {
        let mut endpoint = endpoint(true, true, true);
        receive(&mut endpoint, protect_raw(&[level, 0, 21]));
        assert!(matches!(
            endpoint.next(),
            Some(Effect::Protocol(Output::Protocol(Received::PeerAlert(0))))
        ));
        assert!(matches!(
            endpoint.next(),
            Some(Effect::Protocol(Output::Protocol(Received::CleanEnd)))
        ));
        assert!(matches!(endpoint.read_state(), ReadState::Closed(_)));
        receive(&mut endpoint, protect_raw(&[42, 23]));
        assert!(endpoint.next().is_none());
        assert!(endpoint.close());
        let Some(Effect::Protocol(Output::Alert(wire))) = endpoint.next() else {
            panic!("close must send its alert");
        };
        assert_alert(wire, 1, 0, true);
        assert!(matches!(endpoint.next(), Some(Effect::CloseWrite)));
    }
}

#[test]
fn ticket_retention_caps_even_an_excessive_advertised_lifetime() {
    // RFC 8446 section 4.6.1 permits earlier deletion and requires a seven-day cap.
    let mut tickets = Tickets::<_, 1>::new();
    let lifetime = Lifetime {
        issued_at_ms: 0,
        ticket_lifetime_s: u32::MAX,
        authenticated_at_ms: 0,
        material_lifetime_ms: u64::MAX,
    };
    assert_eq!(tickets.insert(7, &lifetime), Ok(true));
    tickets.expire(Time(604_800_001));
    assert_eq!(tickets.get(0), None);
    assert_eq!(tickets.next_expiry(), None);
}

#[test]
fn aead_adapters_preserve_failure_length_and_reseal_successful_opens() {
    fn check<A: Aead>(cipher: A) {
        for size in [0, 1, 64, 16384] {
            let mut inner: Vec<u8> = (0u8..=u8::MAX)
                .cycle()
                .map(|i| i.wrapping_mul(17))
                .take(size)
                .collect();
            inner.push(23);
            let original = protect_raw(&inner);
            for offset in HEADER..original.len() {
                let mut damaged = original.clone();
                damaged[offset] ^= 1;
                assert!(!cipher.open(&IV, &mut damaged, inner.len()));
                assert_eq!(damaged.len(), original.len());
            }
            let mut opened = original.clone();
            assert!(cipher.open(&IV, &mut opened, inner.len()));
            assert_eq!(&opened[HEADER..HEADER + inner.len()], inner);
            cipher.seal(&IV, &mut opened, inner.len());
            assert_eq!(opened, original);
        }
        let mut damaged = protect_raw(&[42, 23]);
        damaged[HEADER] ^= 1;
        let length = damaged.len();
        let mut owner = vec![0xfa];
        owner.extend_from_slice(&damaged);
        owner.push(0xfb);
        let pointer = owner.as_ptr();
        let mut wire = Piece::new(owner);
        wire.skip(1);
        wire.truncate(length);
        let mut rx = Traffic::new(cipher, IV, UsageLimit::SequenceSpace).unwrap();
        let Err((error, returned)) = rx.open_owned(wire) else {
            panic!("corrupted ciphertext must fail authentication");
        };
        assert_eq!(error, fictionet_engine_tls::record::ProtectError::BadMac);
        assert_eq!(returned.start(), 1);
        assert_eq!(returned.as_ref().len(), length);
        assert_eq!(returned.buffer().as_ptr(), pointer);
        assert_eq!(returned.buffer()[0], 0xfa);
        assert_eq!(returned.buffer()[length + 1], 0xfb);
        assert_eq!(rx.next_sequence(), Some(0));
    }
    check(aead::RustCrypto::new(&KEY));
    check(aead::Ring::new(&KEY));
}
