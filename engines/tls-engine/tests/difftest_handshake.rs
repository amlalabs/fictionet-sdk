//! Differential checks of handshake framing against rustls at every split.

use fictionet_engine_tls::handshake::{Epoch, MessageFragment, Receiver};
use fictionet_proto_tls::body::{self, Body};
use rustls::internal::msgs::codec::Codec;
use rustls::internal::msgs::message::MessagePayload;
use rustls::{ContentType, ProtocolVersion};

#[path = "../../../protocols/tls/tests/support/mod.rs"]
mod vectors;

#[test]
fn published_hellos_reassemble_at_every_boundary_like_the_reference() {
    // RFC 8446 section 5.1; rustls handshake deframer coalesce and append tests.
    for wire in [
        vectors::hex(vectors::CLIENT_HELLO),
        vectors::hex(vectors::SERVER_HELLO),
    ] {
        let parsed =
            MessagePayload::new(ContentType::Handshake, ProtocolVersion::TLSv1_3, &wire).unwrap();
        let MessagePayload::Handshake { parsed, .. } = parsed else {
            panic!("expected handshake");
        };
        let encoded = parsed.get_encoding();
        match body::decode(encoded[0], &encoded[4..]).unwrap() {
            Body::ClientHello(hello) => {
                assert_eq!(hello.legacy_version, 0x0303);
                assert_eq!(
                    &encoded[4 + hello.suites.start..4 + hello.suites.end],
                    &[0x13, 1, 0x13, 3, 0x13, 2]
                );
            }
            Body::ServerHello(hello) => assert_eq!(hello.suite, 0x1301),
            _ => panic!("expected a hello"),
        }
        for split in 1..wire.len() {
            let mut receiver = Receiver::new(Vec::new());
            assert!(matches!(
                receiver
                    .next_message(&wire[..split], 0, Epoch::Plaintext)
                    .unwrap(),
                MessageFragment::Pending
            ));
            let assembled = receiver
                .next_message(&wire[split..], 0, Epoch::Plaintext)
                .unwrap();
            let MessageFragment::Assembled { end, body } = assembled else {
                panic!("the message must complete");
            };
            assert_eq!(end, wire.len() - split);
            assert!(matches!(
                (wire[0], body),
                (1, Body::ClientHello(_)) | (2, Body::ServerHello(_))
            ));
            assert_eq!(receiver.pending(), wire);
        }
    }
}

#[test]
fn fragmented_client_hello_is_accepted_by_both_implementations() {
    // RFC 8446 section 5.1; rustls's actual record deframer receives both records.
    let wire = vectors::hex(vectors::CLIENT_HELLO);
    for split in 1..wire.len() {
        let mut acceptor = rustls::server::Acceptor::default();
        let mut receiver = Receiver::new(Vec::new());
        for (index, fragment) in [&wire[..split], &wire[split..]].into_iter().enumerate() {
            let [high, low] = u16::try_from(fragment.len()).unwrap().to_be_bytes();
            let mut record = vec![22, 3, 3, high, low];
            record.extend_from_slice(fragment);
            assert_eq!(
                acceptor.read_tls(&mut record.as_slice()).unwrap(),
                record.len()
            );
            if index == 0 {
                assert!(acceptor.accept().unwrap().is_none());
                assert!(matches!(
                    receiver
                        .next_message(fragment, 0, Epoch::Plaintext)
                        .unwrap(),
                    MessageFragment::Pending
                ));
            } else {
                let accepted = acceptor.accept().unwrap().expect("complete ClientHello");
                let hello = accepted.client_hello();
                assert_eq!(hello.server_name(), Some("server"));
                let suites: Vec<u16> = hello
                    .cipher_suites()
                    .iter()
                    .copied()
                    .map(u16::from)
                    .collect();
                assert_eq!(suites, [0x1301, 0x1303, 0x1302]);
                assert!(
                    matches!(receiver.next_message(fragment, 0, Epoch::Plaintext).unwrap(), MessageFragment::Assembled { body: Body::ClientHello(_), end } if end == fragment.len())
                );
            }
        }
    }
}

#[test]
fn coalesced_non_boundary_messages_keep_their_distinct_extents() {
    // RFC 8446 section 5.1 permits coalescing; RFC 8448 sends these in one flight.
    let wire = [8, 0, 0, 2, 0, 0, 11, 0, 0, 4, 0, 0, 0, 0];
    let mut receiver = Receiver::new(Vec::new());
    assert!(matches!(
        receiver.next_message(&wire, 0, Epoch::Handshake).unwrap(),
        MessageFragment::Direct {
            end: 6,
            body: Body::EncryptedExtensions(_)
        }
    ));
    assert!(matches!(
        receiver.next_message(&wire, 6, Epoch::Handshake).unwrap(),
        MessageFragment::Direct {
            end: 14,
            body: Body::Certificate(_)
        }
    ));
}

#[test]
fn key_change_messages_must_end_their_record_even_when_fragmented() {
    // RFC 8446 section 5.1 explicitly lists these five message types.
    let mut messages = vec![
        vectors::hex(vectors::CLIENT_HELLO),
        vectors::hex(vectors::SERVER_HELLO),
        vec![5, 0, 0, 0],
        vec![20, 0, 0, 32],
    ];
    messages[3].extend_from_slice(&[7; 32]);
    messages.push(vec![24, 0, 0, 1, 0]);
    for mut wire in messages {
        assert!(body::decode(wire[0], &wire[4..]).is_ok());
        wire.extend_from_slice(&[8, 0, 0, 2, 0, 0]);
        for split in 0..wire.len() - 6 {
            let mut receiver = Receiver::new(Vec::new());
            if split > 0 {
                assert!(matches!(
                    receiver
                        .next_message(&wire[..split], 0, Epoch::Handshake)
                        .unwrap(),
                    MessageFragment::Pending
                ));
            }
            assert!(matches!(
                receiver
                    .next_message(&wire[split..], 0, Epoch::Handshake)
                    .unwrap(),
                MessageFragment::Alert(10)
            ));
        }
    }
}

#[test]
fn handshake_fragments_cannot_cross_key_epochs() {
    // RFC 8446 section 5.1. Test each exposed adjacent epoch transition.
    for (first, next) in [
        (Epoch::Plaintext, Epoch::Handshake),
        (Epoch::Early, Epoch::Handshake),
        (Epoch::Handshake, Epoch::Application(false)),
        (Epoch::Application(false), Epoch::Application(true)),
    ] {
        let mut receiver = Receiver::new(Vec::new());
        assert!(matches!(
            receiver.next_message(&[24, 0], 0, first).unwrap(),
            MessageFragment::Pending
        ));
        assert!(matches!(
            receiver.next_message(&[0, 1, 0], 0, next).unwrap(),
            MessageFragment::Alert(10)
        ));
    }
}

#[test]
fn malformed_handshakes_and_unknown_types_choose_the_required_alert() {
    // RFC 8446 sections 4 and 6: decode_error versus unexpected_message.
    for (wire, alert) in [
        (&[8, 0, 0, 1, 0][..], 50),
        (&[5, 0, 0, 1, 0][..], 50),
        (&[255, 0, 0, 0][..], 10),
    ] {
        for split in 0..wire.len() {
            let mut receiver = Receiver::new(Vec::new());
            if split > 0 {
                assert!(matches!(
                    receiver
                        .next_message(&wire[..split], 0, Epoch::Handshake)
                        .unwrap(),
                    MessageFragment::Pending
                ));
            }
            assert!(
                matches!(receiver.next_message(&wire[split..], 0, Epoch::Handshake).unwrap(), MessageFragment::Alert(code) if code == alert)
            );
        }
    }
}
