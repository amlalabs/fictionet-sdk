//! Differential checks of the TLS 1.3 codecs against RFC 8446 and rustls.

use fictionet_proto_tls::body::{self, Body, ErrorKind};
use fictionet_proto_tls::tls::*;
use fictionet_pz::Read;

mod support;

/// The one structure that takes all of `bytes`.
fn parse<T: Wire>(bytes: &[u8]) -> Result<T, Error> {
    let (value, used) = read::<T>(bytes)?;
    assert_eq!(used, bytes.len(), "one complete structure");
    Ok(value)
}

/// The octets of `value`, whose spans are into `bytes`.
fn emit<T: Wire>(value: &T, bytes: &[u8]) -> Vec<u8> {
    let mut out = vec![0; value.size()];
    assert_eq!(write(value, bytes, &mut out).unwrap(), out.len());
    out
}

#[test]
fn published_hellos_decode_fields_and_encode_the_published_bytes() {
    // RFC 8448 section 3; these expected bytes precede any local encoding.
    let client = support::hex(support::CLIENT_HELLO);
    let server = support::hex(support::SERVER_HELLO);
    for (wire, kind, size) in [(&client, 1, 192), (&server, 2, 86)] {
        let (envelope, rest) = Handshake::read(wire).unwrap();
        assert_eq!(rest, [0u8; 0]);
        assert_eq!(envelope.kind, kind);
        assert_eq!(envelope.body.len(), size);
        let mut written = envelope.header().unwrap().to_vec();
        written.extend_from_slice(envelope.body);
        assert_eq!(written, *wire);
    }
    let bytes = &client[4..];
    let hello = parse::<ClientHello13>(bytes).unwrap();
    assert_eq!(hello.legacy_version, 0x0303);
    assert_eq!(hello.cipher_suites.count, 3);
    assert_eq!(hello.legacy_session_id.len(), 0);
    assert_eq!(hello.extensions.entries.count, 9);
    assert_eq!(emit(&hello, bytes), bytes);
    let bytes = &server[4..];
    let hello = parse::<ServerHello13>(bytes).unwrap();
    assert_eq!(hello.cipher_suite, 0x1301);
    assert_eq!(hello.legacy_compression_method, 0);
    assert_eq!(hello.extensions.entries.count, 2);
    assert!(!hello.is_retry());
    assert_eq!(emit(&hello, bytes), bytes);
}

#[test]
fn published_hellos_refuse_every_truncation() {
    // rustls handshake tests exercise truncation and complete round trips.
    for (wire, kind) in [
        (support::hex(support::CLIENT_HELLO), 1),
        (support::hex(support::SERVER_HELLO), 2),
    ] {
        let (message, rest) = Handshake::read(&wire).unwrap();
        assert_eq!(rest, [0u8; 0]);
        assert_eq!(message.kind, kind);
        assert_eq!(message.body.len(), wire.len() - 4);
        for cut in 0..wire.len() {
            assert_eq!(
                Handshake::read(&wire[..cut]).err(),
                Some(Error::Cut),
                "cut {cut} completed a truncated handshake"
            );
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
    assert_eq!(emit(&extensions, &unknown), unknown);
    let duplicate = [0, 8, 0xfe, 0xed, 0, 0, 0xfe, 0xed, 0, 0];
    assert_eq!(
        read::<Extensions>(&duplicate).err(),
        Some(Error::DuplicateExtension)
    );
    for cut in 0..unknown.len() {
        assert_eq!(
            read::<Extensions>(&unknown[..cut]).err(),
            Some(Error::Cut),
            "cut {cut} completed a truncated extension vector"
        );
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
        assert_eq!(read::<KeyUpdate>(&[value]).err(), Some(Error::Value));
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
        604_800
    );
}

#[test]
fn server_hello_requires_at_least_six_extension_octets() {
    // RFC 8446 section 4.1.3 gives extensions the range six through 65535.
    let mut body = vec![3, 3];
    body.extend_from_slice(&[7; 32]);
    body.extend_from_slice(&[0, 0x13, 1, 0, 0, 0]);
    assert_eq!(read::<ServerHello13>(&body).err(), Some(Error::Length));
}

#[test]
fn plaintext_record_receivers_ignore_the_legacy_record_version() {
    // RFC 8446 section 5.1 and Appendix D require ignoring this received field.
    let wire = [22, 0x7f, 0xff, 0, 1, 1];
    let (record, rest) = PlaintextRecord::read(&wire).unwrap();
    assert_eq!(rest, [0u8; 0]);
    assert_eq!(record.legacy_version, 0x7fff);
    assert_eq!(record.fragment.len(), 1);
    let header = parse::<RecordHeader>(&wire[..5]).unwrap();
    assert_eq!(header.length.get(), 1);
}
