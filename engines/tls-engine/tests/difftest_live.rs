//! Live TLS records produced and consumed by independent rustls endpoints.

#[path = "../benches/support/aead.rs"]
#[allow(dead_code, reason = "the live lane uses the configurable ring adapter")]
mod aead;
#[path = "../benches/support/mod.rs"]
mod crypto;
#[path = "../../../codec/tests/drive/mod.rs"]
mod drive;
mod live_support;

use fictionet_core::{Piece, Source};
use fictionet_engine_tls::control::Output;
use fictionet_engine_tls::delivery::ContentStep;
use fictionet_engine_tls::handshake::Epoch;
use fictionet_engine_tls::read::EarlyReception;
use fictionet_engine_tls::record::{AlertRecord, HEADER, SendBuffer};
use fictionet_engine_tls::transport::{Effect, ReadState};
use fictionet_proto_tls::body::Body;
use live_support::*;
use std::io::{Read as _, Write as _};

#[test]
fn full_handshakes_and_exporters_for_every_suite() {
    for suite in SUITES {
        let configs = Configs::new(suite, false, false, 0);
        let mut pair = configs.connect(&configs.server);
        pair.pump();
        let capture = pair.observe(Early::None);
        capture.check_order(false, false, false);
        capture.check_tickets();
        check_exporters(&pair, suite);
    }
}

#[test]
fn client_authentication_preserves_both_certificate_flights() {
    for suite in SUITES {
        let configs = Configs::new(suite, true, false, 0);
        let mut pair = configs.connect(&configs.server);
        pair.pump();
        pair.observe(Early::None).check_order(true, false, false);
    }
}

#[test]
fn live_fragmented_handshakes_preserve_finished_transcripts() {
    for suite in SUITES {
        let mut configs = Configs::new(suite, true, false, 0);
        std::sync::Arc::get_mut(&mut configs.client)
            .unwrap()
            .max_fragment_size = Some(64);
        std::sync::Arc::get_mut(&mut configs.server)
            .unwrap()
            .max_fragment_size = Some(64);
        let mut pair = configs.connect(&configs.server);
        pair.pump();
        let capture = pair.observe(Early::None);
        capture.check_order(true, false, false);
        assert!(capture.reassembled);
    }
}

#[test]
fn retry_uses_message_hash_and_accepts_compatibility_records_only_in_window() {
    for suite in SUITES {
        let configs = Configs::new(suite, false, true, 0);
        let mut pair = configs.connect(&configs.server);
        pair.pump();
        let capture = pair.observe(Early::None);
        capture.check_order(false, false, true);
        assert!(capture.ccs.iter().any(|&seen| seen));
        for from in [CLIENT, SERVER] {
            let record = pair
                .records
                .iter()
                .find(|(side, wire)| *side == from && wire[0] == 20)
                .expect("rustls compatibility record")
                .1
                .clone();
            for after_finished in [false, true] {
                let mut observer = Observer::new(pair.suite, from);
                if after_finished {
                    observer.first_hello = Some(capture.messages[0].wire.clone());
                    observer.finished = [true, true];
                    observer.install(pair.log.secret(from, false), Epoch::Application(false));
                }
                let mut endpoint = observer.endpoint();
                assert!(matches!(
                    endpoint.receive_content(Piece::new(record.clone())),
                    ContentStep::Taken
                ));
                assert_fatal(&mut endpoint, 10);
            }
        }
    }
}

#[test]
fn tickets_resume_with_last_psk_extension_and_selected_first_identity() {
    for suite in SUITES {
        let configs = Configs::new(suite, false, false, 0);
        let mut first = configs.connect(&configs.server);
        first.pump();
        first.observe(Early::None).check_tickets();
        check_exporters(&first, suite);
        let mut second = configs.connect(&configs.server);
        second.pump();
        assert_eq!(
            second.client.handshake_kind(),
            Some(rustls::HandshakeKind::Resumed)
        );
        assert_eq!(
            second.server.handshake_kind(),
            Some(rustls::HandshakeKind::Resumed)
        );
        let capture = second.observe(Early::None);
        capture.check_order(false, true, false);
        capture.check_psk();
        capture.check_tickets();
        check_exporters(&second, suite);
    }
}

#[test]
fn accepted_early_data_ends_under_the_early_key_then_verifies_finished() {
    for suite in SUITES {
        let configs = Configs::new(suite, false, false, EARLY_LIMIT);
        let mut first = configs.connect(&configs.server);
        first.pump();
        let ticket_limit = first.observe(Early::None).early_ticket_limit();
        assert_eq!(ticket_limit, EARLY_LIMIT);
        let mut second = configs.connect(&configs.server);
        let payload = b"early request from a resumed client";
        second
            .client
            .early_data()
            .expect("early data enabled")
            .write_all(payload)
            .unwrap();
        second.pump();
        assert!(second.client.is_early_data_accepted());
        let mut delivered = Vec::new();
        second
            .server
            .early_data()
            .expect("early data accepted")
            .read_to_end(&mut delivered)
            .unwrap();
        assert_eq!(delivered, payload);
        let capture = second.observe(Early::Accepted(u64::from(ticket_limit)));
        capture.check_order(false, true, false);
        assert_eq!(capture.early, payload);
        assert!(
            capture
                .messages
                .iter()
                .any(|message| matches!(message.body, Body::EndOfEarlyData)
                    && matches!(message.epoch, Epoch::Early))
        );

        let early_record = second
            .records
            .iter()
            .find(|(from, wire)| *from == CLIENT && wire[0] == 23)
            .unwrap()
            .1
            .clone();
        let mut observer = Observer::new(suite, CLIENT);
        observer.first_hello = Some(capture.messages[0].wire.clone());
        observer.early = EarlyReception::Accepted;
        observer.early_secret = Some(second.log.get("CLIENT_EARLY_TRAFFIC_SECRET"));
        observer.early_limit = payload.len() as u64 - 1;
        let mut endpoint = observer.endpoint();
        assert!(matches!(
            endpoint.receive_content(Piece::new(early_record)),
            ContentStep::Taken
        ));
        assert_fatal(&mut endpoint, 10);
    }
}

#[test]
fn accepted_early_data_limit_is_cumulative_across_live_records() {
    for suite in SUITES {
        let configs = Configs::new(suite, false, false, EARLY_LIMIT);
        let mut first = configs.connect(&configs.server);
        first.pump();
        first.observe(Early::None).check_tickets();
        let mut second = configs.connect(&configs.server);
        second
            .client
            .early_data()
            .unwrap()
            .write_all(b"first early record")
            .unwrap();
        second
            .client
            .early_data()
            .unwrap()
            .write_all(b"second early record")
            .unwrap();
        second.pump();
        let capture = second.observe(Early::Accepted(u64::from(EARLY_LIMIT)));
        assert_eq!(capture.early, b"first early recordsecond early record");
        let mut observer = Observer::new(suite, CLIENT);
        observer.first_hello = Some(capture.messages[0].wire.clone());
        observer.early = EarlyReception::Accepted;
        observer.early_secret = Some(second.log.get("CLIENT_EARLY_TRAFFIC_SECRET"));
        observer.early_limit = capture.early.len() as u64 - 1;
        let mut endpoint = observer.endpoint();
        let early_records: Vec<_> = second
            .records
            .iter()
            .take_while(|(from, _)| *from == CLIENT)
            .filter(|(_, wire)| wire[0] == 23)
            .collect();
        for (index, (_, wire)) in early_records.iter().enumerate() {
            assert!(matches!(
                endpoint.receive_content(Piece::new(wire.clone())),
                ContentStep::Taken
            ));
            if index + 1 == early_records.len() {
                assert_fatal(&mut endpoint, 10);
            } else {
                assert!(matches!(
                    endpoint.next(),
                    Some(Effect::Protocol(Output::Protocol(
                        fictionet_engine_tls::delivery::Received::EarlyApplication(_)
                    )))
                ));
                assert!(endpoint.next().is_none());
            }
        }
        assert!(matches!(endpoint.read_state(), ReadState::Failed));
    }
}

#[test]
fn rejected_early_data_skips_before_and_trials_after_server_hello() {
    for suite in SUITES {
        let configs = Configs::new(suite, false, false, EARLY_LIMIT);
        let mut first = configs.connect(&configs.server);
        first.pump();
        let limit = first.observe(Early::None).early_ticket_limit();
        let mut rejecting = (*configs.server).clone();
        rejecting.max_early_data_size = 0;
        let mut second = configs.connect(&std::sync::Arc::new(rejecting));
        let payload = b"discard this early request";
        second
            .client
            .early_data()
            .unwrap()
            .write_all(payload)
            .unwrap();
        second.pump();
        assert!(!second.client.is_early_data_accepted());
        assert!(second.server.early_data().is_none());
        for before in [true, false] {
            let capture = second.observe(Early::Rejected {
                limit: u64::from(limit),
                before,
            });
            capture.check_order(false, true, false);
            assert_eq!(capture.early, []);
            assert!(capture.skipped > 0);
            assert!(
                capture
                    .messages
                    .iter()
                    .filter(|message| message.from == CLIENT)
                    .all(|message| matches!(
                        message.body,
                        Body::ClientHello(_) | Body::Finished(_)
                    ))
            );
        }
    }
}

#[test]
fn rejected_early_garbage_is_bounded_before_and_after_server_hello() {
    // The tlsfuzzer garbage scenario exercises unauthenticatable application records.
    for suite in SUITES {
        let configs = Configs::new(suite, false, false, 0);
        let mut pair = configs.connect(&configs.server);
        pair.pump();
        for before in [true, false] {
            let mut observer = Observer::new(pair.suite, CLIENT);
            observer.first_hello = Some(pair.observe(Early::None).messages[0].wire.clone());
            observer.early = if before {
                EarlyReception::SkipBeforeServerHello
            } else {
                EarlyReception::TrialAfterServerHello
            };
            observer.skip_limit = 64;
            if !before {
                observer.install(pair.log.secret(CLIENT, true), Epoch::Handshake);
            }
            let mut endpoint = observer.endpoint();
            for _ in 0..2 {
                assert!(matches!(
                    endpoint.receive_content(Piece::new(garbage(32))),
                    ContentStep::Taken
                ));
                assert!(matches!(endpoint.read_state(), ReadState::Open(_)));
                assert!(endpoint.next().is_none());
            }
            assert!(matches!(
                endpoint.receive_content(Piece::new(garbage(1))),
                ContentStep::Taken
            ));
            assert_fatal(&mut endpoint, 10);
        }
    }
}

#[test]
fn observed_key_updates_reset_each_direction_and_end_their_records() {
    for suite in SUITES {
        let configs = Configs::new(suite, false, false, 0);
        let mut pair = configs.connect(&configs.server);
        pair.pump();
        let mut expected = [Vec::new(), Vec::new()];
        for round in 0..3 {
            for from in [CLIENT, SERVER] {
                let start = pair.records.len();
                pair.refresh(from);
                let payload = format!("message after update {round} from {from}").into_bytes();
                pair.write(from, &payload);
                expected[from].extend_from_slice(&payload);
                pair.pump();
                assert_eq!(pair.read_application(1 - from), payload);
                let capture = pair.observe(Early::None);
                assert_eq!(capture.application, expected);
                let updates: Vec<_> = capture
                    .messages
                    .iter()
                    .filter(|message| {
                        message.from == from && matches!(message.body, Body::KeyUpdate(_))
                    })
                    .collect();
                assert!(updates.iter().any(|message| message.record >= start));
            }
        }
    }
}

/// RFC 8446 section 6: "alert messages are encrypted as specified by the
/// current connection state". A client that gives up on the server's
/// certificate has the client handshake key from the `ServerHello` on, so its
/// fatal alert is a protected record, which the server opens with that key.
/// OpenSSL 3.0.13 sends it unprotected (see the TLS `OBSERVED.md`). The
/// component crate has no handshake layer to check the certificate, so the
/// test stands in for it, and the abort is the public `internal_failure`.
#[test]
fn client_abort_after_the_server_certificate_is_protected() {
    for suite in SUITES {
        let configs = Configs::new(suite, false, false, 0);
        let mut pair = configs.connect(&configs.server);
        let hello = pair.drain(CLIENT);
        assert_eq!(hello.len(), 1);
        pair.deliver(SERVER, &hello[0]);
        let mut observer = Observer::new(suite, SERVER);
        observer.first_hello = Some(hello[0][HEADER..].to_vec());
        let mut certificate = false;
        for wire in pair.drain(SERVER) {
            if wire[0] == 20 {
                continue;
            }
            for message in observer.record(wire).messages {
                match message.body {
                    Body::ServerHello(_) => {
                        observer.install(pair.log.secret(SERVER, true), Epoch::Handshake);
                    }
                    Body::Certificate(_) => certificate = true,
                    _ => (),
                }
            }
        }
        assert!(certificate, "the server's flight carries its Certificate");
        let mut client = handshake_endpoint(
            suite,
            CLIENT,
            hello[0][HEADER..].to_vec(),
            &pair.log.secret(CLIENT, true),
            &pair.log.secret(SERVER, true),
        );
        assert!(client.internal_failure());
        let Some(Effect::Protocol(Output::Alert(AlertRecord::Protected(record)))) = client.next()
        else {
            panic!("the abort alert is protected")
        };
        assert_eq!(record[0], 23, "outer content type application_data");
        assert!(matches!(
            client.next(),
            Some(Effect::Protocol(Output::Log(80)))
        ));
        assert!(matches!(client.next(), Some(Effect::Failed(80))));
        assert!(matches!(client.next(), Some(Effect::CloseWrite)));
        assert!(client.next().is_none());
        let mut wire = record.as_slice();
        assert_eq!(pair.server.read_tls(&mut wire).unwrap(), record.len());
        assert_eq!(
            pair.server.process_new_packets().unwrap_err(),
            rustls::Error::AlertReceived(rustls::AlertDescription::InternalError),
            "the server opens the alert under the client handshake key"
        );
    }
}

#[test]
fn engine_client_records_are_accepted_by_a_live_server() {
    active_interop(CLIENT);
}

#[test]
fn engine_server_records_are_accepted_by_a_live_client() {
    active_interop(SERVER);
}

#[test]
fn exporter_boundary_disagreements_are_classified_without_pinning_policy() {
    for suite in SUITES {
        let configs = Configs::new(suite, false, false, 0);
        let mut pair = configs.connect(&configs.server);
        pair.pump();
        pair.observe(Early::None).check_order(false, false, false);
        let mut endpoint = exporter_endpoint(suite, &pair.log.get("EXPORTER_SECRET"));
        for (name, label) in [
            ("empty", &[][..]),
            ("nul", &[0][..]),
            ("non ascii", &[128][..]),
            ("too long", &[b'x'; 250][..]),
        ] {
            let reference = pair.client.export_keying_material(vec![0; 32], label, None);
            let accepted = endpoint.export_keying_material(&crypto::Crypto, false, label, None, 32);
            if let Some(Effect::Protocol(Output::Exported { bytes, .. })) = endpoint.next() {
                if let Ok(reference) = &reference {
                    assert_eq!(&bytes, reference);
                }
            } else {
                assert!(!accepted);
            }
            // These labels are outside the RFC exporter input domain.
            println!(
                "{suite:?}: {name} label: engine={accepted}, rustls={}; invalid-input API policy",
                reference.is_ok()
            );
        }
        let length = 255 * suite.hash_len() + 1;
        let reference = pair
            .client
            .export_keying_material(vec![0; length], b"application", None);
        let accepted =
            endpoint.export_keying_material(&crypto::Crypto, false, b"application", None, length);
        println!(
            "{suite:?}: overlong output: engine={accepted}, rustls={}",
            reference.is_ok()
        );
        assert!(!accepted && reference.is_err());
        assert!(endpoint.next().is_none());
    }
}

fn active_interop(from: usize) {
    for suite in SUITES {
        let mut configs = Configs::new(suite, false, false, 0);
        std::sync::Arc::get_mut(&mut configs.server)
            .unwrap()
            .send_tls13_tickets = 0;
        let mut pair = configs.connect(&configs.server);
        pair.pump();
        let capture = pair.observe(Early::None);
        assert_eq!(capture.application[from], []);
        assert!(
            !capture
                .messages
                .iter()
                .any(|message| message.from == from
                    && matches!(message.epoch, Epoch::Application(_)))
        );
        let mut observer = Observer::new(suite, 1 - from);
        observer.first_hello = Some(capture.messages[0].wire.clone());
        observer.finished = [true, true];
        observer.install(pair.log.secret(1 - from, false), Epoch::Application(false));
        // Reconstruct at the application boundary because the dispatcher is absent.
        let secret = pair.log.secret(from, false);
        let mut writer = application_endpoint(suite, from, &secret, 0);
        for size in [0, 1, 16384] {
            let data: Vec<u8> = (0..size)
                .map(|offset| u8::try_from(offset % 251).unwrap())
                .collect();
            send_application(&mut writer, &mut pair, from, &data);
        }
        let mut key = positioned_traffic(suite, &secret, 3);
        let update = seal(&mut key, 22, &[24, 0, 0, 1, 1]);
        pair.deliver(1 - from, &update);
        let next = suite.next_secret(&secret);
        let mut writer = application_endpoint(suite, from, &next, 0);
        let data = b"after our requested key update";
        send_application(&mut writer, &mut pair, from, data);
        pair.write(1 - from, b"reply after updating");
        let reply = pair.drain(1 - from);
        let mut messages = Vec::new();
        let mut application = Vec::new();
        for wire in reply {
            let event = observer.record(wire);
            messages.extend(event.messages);
            if !event.application.is_empty() {
                assert!(
                    matches!(
                        messages.first().map(|message| message.body),
                        Some(Body::KeyUpdate(0))
                    ),
                    "requested update must precede peer application data"
                );
            }
            application.extend(event.application);
        }
        assert!(matches!(
            messages.first().map(|message| message.body),
            Some(Body::KeyUpdate(0))
        ));
        assert_eq!(application, b"reply after updating");
        assert!(matches!(observer.epoch, Epoch::Application(true)));
        assert!(observer.sequence > 0);
        assert!(writer.close());
        let Some(Effect::Protocol(Output::Alert(AlertRecord::Protected(record)))) = writer.next()
        else {
            panic!("protected close notification")
        };
        let state = pair.deliver(1 - from, record.as_ref());
        assert!(state.peer_has_closed());
        assert_eq!(pair.read_one(1 - from).unwrap(), 0);
    }
}

fn send_application(writer: &mut Endpoint, pair: &mut Pair, from: usize, data: &[u8]) {
    assert!(
        writer
            .application(Piece::new(data.to_vec()), SendBuffer::new())
            .is_ok()
    );
    let Some(Effect::Protocol(Output::Record(record))) = writer.next() else {
        panic!("sealed application record")
    };
    pair.deliver(1 - from, record.wire());
    assert_eq!(pair.read_application(1 - from), data);
}

fn check_exporters(pair: &Pair, suite: Suite) {
    // Exporter state is installed separately from record traffic state.
    let mut endpoint = exporter_endpoint(suite, &pair.log.get("EXPORTER_SECRET"));
    for label in [b"application".as_slice(), b"EXPORTER-channel", &[b'x'; 249]] {
        for len in [1, 32, 255 * suite.hash_len()] {
            for context in [
                None,
                Some(&[][..]),
                Some(b"context".as_slice()),
                Some(&[0, 255, 1][..]),
            ] {
                let mut expected = vec![0; len];
                pair.client
                    .export_keying_material(&mut expected, label, context)
                    .unwrap();
                assert_eq!(
                    pair.server
                        .export_keying_material(vec![0; len], label, context)
                        .unwrap(),
                    expected
                );
                assert!(endpoint.export_keying_material(
                    &crypto::Crypto,
                    false,
                    label,
                    context,
                    len
                ));
                assert!(
                    matches!(endpoint.next(), Some(Effect::Protocol(Output::Exported { bytes, early: false })) if bytes == expected)
                );
            }
        }
    }
    for context in [None, Some(&[][..])] {
        assert!(endpoint.export_keying_material(
            &crypto::Crypto,
            false,
            b"same context",
            context,
            32
        ));
        let Some(Effect::Protocol(Output::Exported { bytes, .. })) = endpoint.next() else {
            panic!("exported bytes")
        };
        assert_eq!(
            bytes,
            pair.client
                .export_keying_material(vec![0; 32], b"same context", None)
                .unwrap()
        );
    }
}

fn garbage(size: usize) -> Vec<u8> {
    let mut record = vec![23, 3, 3, 0, u8::try_from(size).unwrap()];
    record.resize(5 + size, 0xa5);
    record
}
