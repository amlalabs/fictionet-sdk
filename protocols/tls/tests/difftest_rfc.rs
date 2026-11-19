use fictionet_codec::{Fed, layout::Layout};
use fictionet_proto_tls::body::{self, Body, ErrorKind};
use fictionet_proto_tls::tls::*;

#[path = "../../../codec/tests/drive/mod.rs"]
mod drive;
mod support;

fn parse<L: Layout<'static>>(bytes: &[u8]) -> Result<L::Value, L::Error> {
    let results = drive::run(L::parser(), &[bytes]).map_err(Into::into)?;
    let mut completed = results.into_iter().filter_map(|part| match part {
        Fed::Last(value) => Some(value),
        _ => None,
    });
    let value = completed.next().expect("one complete structure");
    assert!(completed.next().is_none());
    Ok(value)
}

#[test]
fn published_hellos_decode_fields_and_encode_the_published_bytes() {
    // RFC 8448 section 3; these expected bytes precede any local encoding.
    let client = support::hex(support::CLIENT_HELLO);
    let server = support::hex(support::SERVER_HELLO);
    for (wire, kind, size) in [(&client, 1, 192), (&server, 2, 86)] {
        let envelope = parse::<Handshake>(wire).unwrap();
        assert_eq!(envelope.kind, kind);
        assert_eq!(envelope.body.len(), size);
        assert_eq!(
            drive::emit_in(Handshake::emitter(&envelope, wire).unwrap(), 7),
            *wire
        );
    }
    let bytes = &client[4..];
    let hello = parse::<ClientHello13>(bytes).unwrap();
    assert_eq!(hello.legacy_version, 0x0303);
    assert_eq!(hello.cipher_suites.count, 3);
    assert_eq!(hello.legacy_session_id.len(), 0);
    assert_eq!(hello.extensions.entries.count, 9);
    assert_eq!(
        drive::emit_in(ClientHello13::emitter(&hello, bytes).unwrap(), 11),
        bytes
    );
    let bytes = &server[4..];
    let hello = parse::<ServerHello13>(bytes).unwrap();
    assert_eq!(hello.cipher_suite, 0x1301);
    assert_eq!(hello.legacy_compression_method, 0);
    assert_eq!(hello.extensions.entries.count, 2);
    assert!(!hello.is_retry());
    assert_eq!(
        drive::emit_in(ServerHello13::emitter(&hello, bytes).unwrap(), 3),
        bytes
    );
}

#[test]
fn published_hello_fields_survive_every_single_split() {
    // rustls handshake tests exercise truncation and complete round trips.
    for (wire, kind) in [
        (support::hex(support::CLIENT_HELLO), 1),
        (support::hex(support::SERVER_HELLO), 2),
    ] {
        for split in 0..=wire.len() {
            let values =
                drive::run(Handshake::parser(), &[&wire[..split], &wire[split..]]).unwrap();
            let Some(Fed::Last(message)) = values.last() else {
                panic!("the handshake must complete");
            };
            assert_eq!(message.kind, kind);
            assert_eq!(message.body.len(), wire.len() - 4);
        }
        for cut in 0..wire.len() {
            if let Ok(events) = drive::run(Handshake::parser(), &[&wire[..cut]]) {
                assert!(
                    !events.iter().any(Fed::is_last),
                    "cut {cut} completed a truncated handshake"
                );
            }
        }
    }
}

#[test]
fn structured_handshake_vectors_reject_truncation_and_trailing_bytes() {
    // RFC 8446 sections 4.3 through 4.6; rustls can_detect_truncation_of_all_tls13_handshake_payloads.
    let cases = [
        (8, vec![0, 0]),
        (11, vec![0, 0, 0, 6, 0, 0, 1, 0x42, 0, 0]),
        (13, vec![0, 0, 8, 0, 13, 0, 4, 0, 2, 8, 4]),
        (15, vec![8, 4, 0, 1, 0x42]),
        (4, vec![0, 0, 0, 30, 0, 0, 0, 9, 0, 0, 1, 0x42, 0, 0]),
        (24, vec![1]),
    ];
    for (kind, bytes) in cases {
        assert!(body::decode(kind, &bytes).is_ok(), "kind {kind}");
        for cut in 0..bytes.len() {
            assert!(
                matches!(body::decode(kind, &bytes[..cut]), Err(ErrorKind::Malformed)),
                "kind {kind}, cut {cut}"
            );
        }
        let mut extra = bytes;
        extra.push(0);
        assert!(matches!(
            body::decode(kind, &extra),
            Err(ErrorKind::Malformed)
        ));
    }
}

#[test]
fn unknown_extensions_are_retained_and_duplicates_are_rejected() {
    // RFC 8446 section 4.2; rustls client_extensions_decode_checks_duplicates.
    let unknown = [0, 4, 0xfe, 0xed, 0, 0];
    let extensions = parse::<Extensions>(&unknown).unwrap();
    assert_eq!(extensions.entries.count, 1);
    assert_eq!(
        drive::emit_in(Extensions::emitter(&extensions, &unknown).unwrap(), 2),
        unknown
    );
    let duplicate = [0, 8, 0xfe, 0xed, 0, 0, 0xfe, 0xed, 0, 0];
    assert_eq!(
        parse::<Extensions>(&duplicate),
        Err(Error::DuplicateExtension)
    );
    for cut in 0..unknown.len() {
        if let Ok(events) = drive::run(Extensions::parser(), &[&unknown[..cut]]) {
            assert!(
                !events.iter().any(Fed::is_last),
                "cut {cut} completed a truncated extension vector"
            );
        }
    }
}

#[test]
fn key_update_empty_early_end_and_ticket_bounds_follow_the_wire_grammar() {
    // RFC 8446 sections 4.5, 4.6.1 and 4.6.3.
    for request_update in [0, 1] {
        assert_eq!(
            parse::<KeyUpdate>(&[request_update])
                .unwrap()
                .request_update,
            request_update
        );
    }
    for value in 2..=255 {
        assert_eq!(parse::<KeyUpdate>(&[value]), Err(Error::Value));
    }
    assert!(matches!(body::decode(5, &[]), Ok(Body::EndOfEarlyData)));
    assert!(matches!(body::decode(5, &[0]), Err(ErrorKind::Malformed)));
    let empty_ticket = [0, 0, 0, 30, 0, 0, 0, 9, 0, 0, 0, 0, 0];
    assert!(matches!(
        body::decode(4, &empty_ticket),
        Err(ErrorKind::Malformed)
    ));
    let ticket = [0, 9, 0x3a, 0x80, 0, 0, 0, 9, 0, 0, 1, 0x42, 0, 0];
    assert_eq!(
        parse::<NewSessionTicket13>(&ticket).unwrap().lifetime,
        604800
    );
}

#[test]
#[ignore = "Rust is wrong: TLS thirteen ServerHello codec accepts fewer than six extension octets, contrary to RFC 8446 section 4.1.3"]
fn server_hello_requires_at_least_six_extension_octets() {
    // RFC 8446 section 4.1.3 gives extensions the range six through 65535.
    let mut body = vec![3, 3];
    body.extend_from_slice(&[7; 32]);
    body.extend_from_slice(&[0, 0x13, 1, 0, 0, 0]);
    assert!(drive::run(ServerHello13::parser(), &[&body]).is_err());
}

#[test]
#[ignore = "Rust is wrong: plaintext receive codecs reject legacy record versions that RFC 8446 section 5.1 requires ignoring"]
fn plaintext_record_receivers_ignore_the_legacy_record_version() {
    // RFC 8446 section 5.1 and Appendix D require ignoring this received field.
    let wire = [22, 0x7f, 0xff, 0, 1, 1];
    let record = parse::<PlaintextRecord>(&wire).unwrap();
    assert_eq!(record.legacy_version, 0x7fff);
    assert_eq!(record.fragment.len(), 1);
    let header = parse::<RecordHeader>(&wire[..5]).unwrap();
    assert_eq!(header.length, 1);
}
