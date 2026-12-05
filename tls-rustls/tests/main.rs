//! Integration tests for `fictionet-tls-rustls`: every row of the byte-stream
//! close and failure mapping against a real `rustls::ClientConnection`, plus
//! `fictionet-engine-http1` running unchanged over `TlsServer` over `SocketStream`.

use std::collections::VecDeque;
use std::io::{self, Cursor, Read, Write};
use std::sync::Arc;

use fictionet_codec::parse::Span;
use fictionet_codec::{Down, Holds, Room, SM, Source, Up, Wake};
use fictionet_core::Time;
use fictionet_crypto::{EcdsaP256Sha256, Random, Sign};
use fictionet_engine_http1::{
    BodyKind, Command as HttpCommand, Config as HttpConfig, Event as HttpEvent, Field, Head, Http1,
    Limits, NoClock, ResponseContext, Version,
};
use fictionet_interface_byte_stream::socket::{
    MakeBuffer, RecvOutcome, SendOutcome, SocketStream, TcpSocketFacade,
};
use fictionet_proto_http1::http1 as proto;
use fictionet_tls_rustls::{
    Command, Config, Control, Event, Failure, Octets, ReceiveEnd, TlsServer,
};
use rustls::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer, ServerName, UnixTime};
use rustls::{
    AlertDescription, ClientConfig, ClientConnection, DigitallySignedStruct, ServerConfig,
    SignatureScheme,
};

#[derive(Clone)]
struct VecMake;

impl MakeBuffer<Vec<u8>> for VecMake {
    fn alloc(&mut self, len: usize) -> Option<Vec<u8>> {
        Some(vec![0u8; len])
    }
}

struct FixedRandom(u8);

impl Random for FixedRandom {
    fn fill(&mut self, out: &mut [u8]) {
        for byte in out {
            self.0 = self.0.wrapping_add(17);
            *byte = self.0;
        }
    }
}

fn der_tlv(tag: u8, body: &[u8]) -> Vec<u8> {
    let mut out = vec![tag];
    if body.len() < 128 {
        out.push(body.len() as u8);
    } else if body.len() < 256 {
        out.push(0x81);
        out.push(body.len() as u8);
    } else {
        out.push(0x82);
        out.push((body.len() >> 8) as u8);
        out.push((body.len() & 0xff) as u8);
    }
    out.extend_from_slice(body);
    out
}

fn der_seq(parts: &[Vec<u8>]) -> Vec<u8> {
    let mut body = Vec::new();
    for part in parts {
        body.extend_from_slice(part);
    }
    der_tlv(0x30, &body)
}

fn der_int(bytes: &[u8]) -> Vec<u8> {
    let mut trimmed = bytes;
    while trimmed.len() > 1 && trimmed[0] == 0 {
        trimmed = &trimmed[1..];
    }
    let mut body = Vec::new();
    if trimmed[0] & 0x80 != 0 {
        body.push(0);
    }
    body.extend_from_slice(trimmed);
    der_tlv(0x02, &body)
}

fn der_bit_string(bytes: &[u8]) -> Vec<u8> {
    let mut body = Vec::with_capacity(bytes.len() + 1);
    body.push(0);
    body.extend_from_slice(bytes);
    der_tlv(0x03, &body)
}

fn test_cert_and_key() -> (CertificateDer<'static>, PrivateKeyDer<'static>) {
    let mut seed = [0x42u8; 32];
    seed[0] = 0x11;
    let key = EcdsaP256Sha256::private(&seed).expect("valid P-256 secret");
    let mut pub_key = [0u8; 65];
    let pub_len = EcdsaP256Sha256::public(&key, &mut pub_key).expect("public key");
    let pub_bytes = &pub_key[..pub_len];

    let alg_ecdsa_sha256 = der_seq(&[der_tlv(
        0x06,
        &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02],
    )]);
    let oid_ec_pub = der_tlv(0x06, &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]);
    let oid_p256 = der_tlv(0x06, &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]);
    let spki = der_seq(&[
        der_seq(&[oid_ec_pub.clone(), oid_p256.clone()]),
        der_bit_string(pub_bytes),
    ]);
    let cn = der_seq(&[der_tlv(
        0x31,
        &der_seq(&[
            der_tlv(0x06, &[0x55, 0x04, 0x03]),
            der_tlv(0x0c, b"example.test"),
        ]),
    )]);
    let validity = der_seq(&[
        der_tlv(0x17, b"250101000000Z"),
        der_tlv(0x17, b"350101000000Z"),
    ]);
    let tbs = der_seq(&[
        der_tlv(0xa0, &der_int(&[2])),
        der_int(&[1]),
        alg_ecdsa_sha256.clone(),
        cn.clone(),
        validity,
        cn,
        spki,
    ]);
    let mut rng = FixedRandom(1);
    let mut sig_buf = [0u8; 80];
    let sig_len = EcdsaP256Sha256::sign(&key, &mut rng, &tbs, &mut sig_buf).expect("sign cert");
    let cert_der = der_seq(&[tbs, alg_ecdsa_sha256, der_bit_string(&sig_buf[..sig_len])]);

    let sec1 = der_seq(&[
        der_int(&[1]),
        der_tlv(0x04, &seed),
        der_tlv(0xa1, &der_bit_string(pub_bytes)),
    ]);
    let pkcs8 = der_seq(&[
        der_int(&[0]),
        der_seq(&[oid_ec_pub, oid_p256]),
        der_tlv(0x04, &sec1),
    ]);

    (
        CertificateDer::from(cert_der),
        PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(pkcs8)),
    )
}

#[derive(Debug)]
struct AcceptAnyCert;

impl ServerCertVerifier for AcceptAnyCert {
    fn verify_server_cert(
        &self,
        _: &CertificateDer<'_>,
        _: &[CertificateDer<'_>],
        _: &ServerName<'_>,
        _: &[u8],
        _: UnixTime,
    ) -> Result<ServerCertVerified, rustls::Error> {
        Ok(ServerCertVerified::assertion())
    }

    fn verify_tls12_signature(
        &self,
        _: &[u8],
        _: &CertificateDer<'_>,
        _: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        Ok(HandshakeSignatureValid::assertion())
    }

    fn verify_tls13_signature(
        &self,
        _: &[u8],
        _: &CertificateDer<'_>,
        _: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        Ok(HandshakeSignatureValid::assertion())
    }

    fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
        vec![
            SignatureScheme::ECDSA_NISTP256_SHA256,
            SignatureScheme::RSA_PSS_SHA256,
            SignatureScheme::ED25519,
        ]
    }
}

#[allow(deprecated)]
fn test_provider() -> Arc<rustls::crypto::CryptoProvider> {
    Arc::new(rustls::crypto::ring::default_provider())
}

fn tls_configs() -> (Arc<ServerConfig>, Arc<ClientConfig>) {
    let provider = test_provider();
    let (cert, key) = test_cert_and_key();
    let mut server = ServerConfig::builder_with_provider(Arc::clone(&provider))
        .with_safe_default_protocol_versions()
        .expect("protocol versions")
        .with_no_client_auth()
        .with_single_cert(vec![cert], key)
        .expect("server cert");
    server.alpn_protocols = vec![b"http/1.1".to_vec()];

    let mut client = ClientConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .expect("protocol versions")
        .dangerous()
        .with_custom_certificate_verifier(Arc::new(AcceptAnyCert))
        .with_no_client_auth();
    client.alpn_protocols = vec![b"http/1.1".to_vec()];
    (Arc::new(server), Arc::new(client))
}

fn make_pair(config: Config) -> (TlsServer<Vec<u8>, VecMake>, ClientConnection) {
    let (server_cfg, client_cfg) = tls_configs();
    let client_conn = ClientConnection::new(
        client_cfg,
        ServerName::try_from("example.test").expect("sni"),
    )
    .expect("client conn");
    let tls = TlsServer::new(&server_cfg, config, VecMake).expect("valid config");
    (tls, client_conn)
}

const fn default_config() -> Config {
    Config {
        plaintext_octets: 16 * 1024,
        record_octets: 32 * 1024,
        segment: 4096,
        backing: 4096,
    }
}

struct One<T>(Option<T>);

impl<T> One<T> {
    const fn new(item: T) -> Self {
        Self(Some(item))
    }

    const fn is_empty(&self) -> bool {
        self.0.is_none()
    }
}

impl<T> Source<T> for One<T> {
    fn next(&mut self) -> Option<T> {
        self.0.take()
    }

    fn front(&self) -> Option<&T> {
        self.0.as_ref()
    }

    fn discard(&mut self) {
        self.0 = None;
    }

    fn octets(&self) -> (&[u8], &[u8]) {
        (&[], &[])
    }
}

const NOW: Time = Time(1);

fn send_upper(
    tls: &mut TlsServer<Vec<u8>, VecMake>,
    cmd: Command<Vec<u8>>,
) -> Result<(), Command<Vec<u8>>> {
    let mut src = One::new(Down(cmd));
    let _ = SM::<Down<Command<Vec<u8>>>>::step(tls, NOW, &mut src);
    match src.0 {
        None => Ok(()),
        Some(Down(cmd)) => Err(cmd),
    }
}

fn send_control(tls: &mut TlsServer<Vec<u8>, VecMake>, control: Control) {
    let mut src = One::new(Down(control));
    let _ = SM::<Down<Control>>::step(tls, NOW, &mut src);
    assert!(src.is_empty(), "Control must always be accepted");
}

fn recv_upper(tls: &mut TlsServer<Vec<u8>, VecMake>) -> Option<Event<Vec<u8>>> {
    if !Holds::<Up<Event<Vec<u8>>>>::holds(tls) {
        return None;
    }
    Source::<Up<Event<Vec<u8>>>>::next(tls).map(|Up(ev)| ev)
}

fn send_lower(
    tls: &mut TlsServer<Vec<u8>, VecMake>,
    event: Event<Vec<u8>>,
) -> Result<(), Event<Vec<u8>>> {
    let mut src = One::new(Up(event));
    let _ = SM::<Up<Event<Vec<u8>>>>::step(tls, NOW, &mut src);
    match src.0 {
        None => Ok(()),
        Some(Up(ev)) => Err(ev),
    }
}

fn recv_lower(tls: &mut TlsServer<Vec<u8>, VecMake>) -> Option<Command<Vec<u8>>> {
    if !Holds::<Down<Command<Vec<u8>>>>::holds(tls) {
        return None;
    }
    Source::<Down<Command<Vec<u8>>>>::next(tls).map(|Down(cmd)| cmd)
}

fn pump_lower_stream<const N: usize>(
    tls: &mut TlsServer<Vec<u8>, VecMake>,
    stream: &mut SocketStream<Vec<u8>, N>,
    now: Time,
) {
    let _ = SM::<Up<Event<Vec<u8>>>>::step(tls, now, stream);
    let _ = SM::<Down<Command<Vec<u8>>>>::step(stream, now, tls);
    let _ = SM::<Up<Event<Vec<u8>>>>::step(tls, now, stream);
}

fn pump_direct(
    tls: &mut TlsServer<Vec<u8>, VecMake>,
    client: &mut ClientConnection,
) -> (Vec<Command<Vec<u8>>>, Vec<u8>) {
    let mut down_controls = Vec::new();
    let mut client_plain = Vec::new();
    for _ in 0..64 {
        let mut moved = false;

        while client.wants_write() && Room::<Up<Event<Vec<u8>>>>::room(tls) {
            let mut buf = Vec::new();
            let n = client.write_tls(&mut buf).expect("client write_tls");
            if n == 0 {
                break;
            }
            for chunk in buf.chunks(1024) {
                if send_lower(
                    tls,
                    Event::Data {
                        span: Octets::new(chunk.to_vec()),
                    },
                )
                .is_ok()
                {
                    moved = true;
                }
            }
        }

        while let Some(cmd) = recv_lower(tls) {
            moved = true;
            match cmd {
                Command::Write { span } => {
                    let mut cursor = Cursor::new(span.bytes());
                    while (cursor.position() as usize) < span.len() {
                        let read = client.read_tls(&mut cursor).expect("client read_tls");
                        if read == 0 {
                            break;
                        }
                        let _ = client.process_new_packets();
                    }
                }
                other => down_controls.push(other),
            }
        }

        let mut scratch = [0u8; 4096];
        loop {
            match client.reader().read(&mut scratch) {
                Ok(0) => break,
                Ok(n) => {
                    client_plain.extend_from_slice(&scratch[..n]);
                    moved = true;
                }
                Err(err) if err.kind() == io::ErrorKind::WouldBlock => break,
                Err(_) => break,
            }
        }

        if !moved {
            break;
        }
    }
    (down_controls, client_plain)
}

#[test]
fn handshake_session_and_write_data_flow() {
    let (mut tls, mut client) = make_pair(default_config());
    assert!(tls.session().is_none());

    client.writer().write_all(b"hello tls").expect("write");

    let (controls, _) = pump_direct(&mut tls, &mut client);
    assert!(controls.is_empty());
    let session = tls.session().expect("session ready after handshake");
    assert_eq!(session.alpn_protocol(), Some(&b"http/1.1"[..]));
    assert_eq!(session.server_name(), Some("example.test"));

    let mut received = Vec::new();
    while let Some(event) = recv_upper(&mut tls) {
        match event {
            Event::Data { span } => received.extend_from_slice(span.bytes()),
            _ => panic!("unexpected upper event"),
        }
    }
    assert_eq!(received, b"hello tls");

    assert!(
        send_upper(
            &mut tls,
            Command::Write {
                span: Octets::new(b"server reply".to_vec()),
            },
        )
        .is_ok()
    );
    let (_, client_got) = pump_direct(&mut tls, &mut client);
    assert_eq!(client_got, b"server reply");
}

#[test]
fn finish_write_sends_close_notify_and_finish_down_while_keep_reading() {
    let (mut tls, mut client) = make_pair(default_config());
    let _ = pump_direct(&mut tls, &mut client);
    assert!(tls.session().is_some());

    assert!(
        send_upper(
            &mut tls,
            Command::Write {
                span: Octets::new(b"final-from-server".to_vec()),
            },
        )
        .is_ok()
    );
    assert!(send_upper(&mut tls, Command::FinishWrite).is_ok());

    let (controls, client_got) = pump_direct(&mut tls, &mut client);
    assert_eq!(client_got, b"final-from-server");
    assert_eq!(controls.len(), 1);
    assert!(matches!(controls[0], Command::FinishWrite));
    assert!(recv_upper(&mut tls).is_none());

    let mut tmp = [0u8; 8];
    assert_eq!(client.reader().read(&mut tmp).expect("eof"), 0);

    assert!(send_lower(&mut tls, Event::WriteFinished).is_ok());
    assert!(matches!(recv_upper(&mut tls), Some(Event::WriteFinished)));
    assert!(recv_upper(&mut tls).is_none());

    client.writer().write_all(b"after-half-close").expect("w");
    client.send_close_notify();
    let _ = pump_direct(&mut tls, &mut client);

    let mut got = Vec::new();
    let mut ended_normal = false;
    while let Some(ev) = recv_upper(&mut tls) {
        match ev {
            Event::Data { span } => got.extend_from_slice(span.bytes()),
            Event::Ended(ReceiveEnd::Normal) => ended_normal = true,
            _ => panic!("unexpected event after half-close"),
        }
    }
    assert_eq!(got, b"after-half-close");
    assert!(ended_normal);
}

#[test]
fn close_sends_close_notify_and_close_down_then_passes_write_finished_and_closed() {
    let (mut tls, mut client) = make_pair(default_config());
    let _ = pump_direct(&mut tls, &mut client);

    assert!(
        send_upper(
            &mut tls,
            Command::Write {
                span: Octets::new(b"bye".to_vec()),
            },
        )
        .is_ok()
    );
    assert!(send_upper(&mut tls, Command::Close).is_ok());

    let (controls, client_got) = pump_direct(&mut tls, &mut client);
    assert_eq!(client_got, b"bye");
    assert_eq!(controls.len(), 1);
    assert!(matches!(controls[0], Command::Close));

    let mut tmp = [0u8; 8];
    assert_eq!(client.reader().read(&mut tmp).expect("eof"), 0);

    assert!(send_lower(&mut tls, Event::WriteFinished).is_ok());
    assert!(send_lower(&mut tls, Event::Closed).is_ok());
    assert!(matches!(recv_upper(&mut tls), Some(Event::WriteFinished)));
    assert!(matches!(recv_upper(&mut tls), Some(Event::Closed)));
    assert!(recv_upper(&mut tls).is_none());
    assert_eq!(Wake::wake(&tls), None);
}

#[test]
fn abort_sends_abort_down_immediately_without_close_notify() {
    let (mut tls, mut client) = make_pair(default_config());
    let _ = pump_direct(&mut tls, &mut client);

    assert!(send_upper(&mut tls, Command::Abort).is_ok());
    let first = recv_lower(&mut tls).expect("abort down");
    assert!(matches!(first, Command::Abort));
    assert!(recv_lower(&mut tls).is_none(), "no alert may follow Abort");

    assert!(send_lower(&mut tls, Event::Closed).is_ok());
    assert!(matches!(recv_upper(&mut tls), Some(Event::Closed)));
    assert!(recv_upper(&mut tls).is_none());
    assert_eq!(Wake::wake(&tls), None);
}

#[test]
fn lower_ended_without_close_notify_emits_truncated() {
    let (mut tls, mut client) = make_pair(default_config());
    let _ = pump_direct(&mut tls, &mut client);

    client.writer().write_all(b"partial").expect("write");
    let _ = pump_direct(&mut tls, &mut client);
    assert!(send_lower(&mut tls, Event::Ended(ReceiveEnd::Normal)).is_ok());

    let mut got = Vec::new();
    let mut truncated = false;
    while let Some(ev) = recv_upper(&mut tls) {
        match ev {
            Event::Data { span } => got.extend_from_slice(span.bytes()),
            Event::Ended(ReceiveEnd::Truncated) => truncated = true,
            _ => panic!("expected Data then Ended(Truncated)"),
        }
    }
    assert_eq!(got, b"partial");
    assert!(truncated);
}

#[test]
fn lower_read_failed_emits_truncated_while_writing_continues() {
    let (mut tls, mut client) = make_pair(default_config());
    let _ = pump_direct(&mut tls, &mut client);

    assert!(send_lower(&mut tls, Event::ReadFailed(Failure { code: 7 })).is_ok());
    assert!(matches!(
        recv_upper(&mut tls),
        Some(Event::Ended(ReceiveEnd::Truncated))
    ));

    assert!(
        send_upper(
            &mut tls,
            Command::Write {
                span: Octets::new(b"still-writing".to_vec()),
            },
        )
        .is_ok()
    );
    let (_, client_got) = pump_direct(&mut tls, &mut client);
    assert_eq!(client_got, b"still-writing");
}

#[test]
fn lower_write_failed_and_failed_end_tls_without_sending_alert() {
    for event in [
        Event::WriteFailed(Failure { code: 9 }),
        Event::Failed(Failure { code: 11 }),
    ] {
        let expected_code = match event {
            Event::WriteFailed(f) | Event::Failed(f) => f.code,
            _ => unreachable!(),
        };
        let (mut tls, mut client) = make_pair(default_config());
        let _ = pump_direct(&mut tls, &mut client);

        assert!(send_lower(&mut tls, event).is_ok());
        assert!(
            recv_lower(&mut tls).is_none(),
            "no alert sent into broken lower direction"
        );
        assert!(matches!(
            recv_upper(&mut tls),
            Some(Event::Failed(Failure { code })) if code == expected_code
        ));

        // A later upper Write must not emit records down or a duplicate failure.
        let _ = send_upper(
            &mut tls,
            Command::Write {
                span: Octets::new(b"nope".to_vec()),
            },
        );
        assert!(recv_lower(&mut tls).is_none());
        assert!(recv_upper(&mut tls).is_none());
    }
}

#[test]
fn tls_protocol_error_sends_fatal_alert_down_then_failed_up() {
    let (mut tls, mut client) = make_pair(default_config());
    let _ = pump_direct(&mut tls, &mut client);

    let garbage = vec![0xff, 0x03, 0x03, 0x00, 0x05, 1, 2, 3, 4, 5];
    assert!(
        send_lower(
            &mut tls,
            Event::Data {
                span: Octets::new(garbage),
            },
        )
        .is_ok()
    );

    let mut alert_wire = Vec::new();
    while let Some(cmd) = recv_lower(&mut tls) {
        if let Command::Write { span } = cmd {
            alert_wire.extend_from_slice(span.bytes());
        }
    }
    assert!(!alert_wire.is_empty(), "fatal alert record must go down");

    // Feed the encrypted alert record into the peer client so we observe the
    // exact AlertDescription that was sent on the wire.
    let mut cursor = Cursor::new(alert_wire.as_slice());
    let mut received_alert = None;
    while (cursor.position() as usize) < alert_wire.len() {
        let n = client.read_tls(&mut cursor).expect("client read alert");
        if n == 0 {
            break;
        }
        if let Err(rustls::Error::AlertReceived(desc)) = client.process_new_packets() {
            received_alert = Some(desc);
            break;
        }
    }
    let received_alert = received_alert.expect("peer must decrypt fatal alert");
    let expected = u64::from(u8::from(received_alert));
    let up_code = match recv_upper(&mut tls) {
        Some(Event::Failed(Failure { code })) => code,
        other => panic!("expected Failed up, got {}", other.is_some()),
    };
    assert_eq!(
        up_code, expected,
        "Failed code {up_code} must equal encrypted alert byte {expected}"
    );
}

#[test]
fn peer_fatal_alert_emits_failed_up_and_sends_nothing_more() {
    #[derive(Debug)]
    struct RejectAll;
    impl ServerCertVerifier for RejectAll {
        fn verify_server_cert(
            &self,
            _: &CertificateDer<'_>,
            _: &[CertificateDer<'_>],
            _: &ServerName<'_>,
            _: &[u8],
            _: UnixTime,
        ) -> Result<ServerCertVerified, rustls::Error> {
            Err(rustls::Error::InvalidCertificate(
                rustls::CertificateError::UnknownIssuer,
            ))
        }
        fn verify_tls12_signature(
            &self,
            _: &[u8],
            _: &CertificateDer<'_>,
            _: &DigitallySignedStruct,
        ) -> Result<HandshakeSignatureValid, rustls::Error> {
            Ok(HandshakeSignatureValid::assertion())
        }
        fn verify_tls13_signature(
            &self,
            _: &[u8],
            _: &CertificateDer<'_>,
            _: &DigitallySignedStruct,
        ) -> Result<HandshakeSignatureValid, rustls::Error> {
            Ok(HandshakeSignatureValid::assertion())
        }
        fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
            vec![SignatureScheme::ECDSA_NISTP256_SHA256]
        }
    }

    let (server_cfg, _) = tls_configs();
    let provider = test_provider();
    let bad_client_cfg = Arc::new(
        ClientConfig::builder_with_provider(provider)
            .with_safe_default_protocol_versions()
            .expect("versions")
            .dangerous()
            .with_custom_certificate_verifier(Arc::new(RejectAll))
            .with_no_client_auth(),
    );
    let mut server_tls = TlsServer::new(&server_cfg, default_config(), VecMake).expect("tls");
    let mut bad_client = ClientConnection::new(
        bad_client_cfg,
        ServerName::try_from("example.test").expect("sni"),
    )
    .expect("client");

    let _ = pump_direct(&mut server_tls, &mut bad_client);

    let expected = u64::from(u8::from(AlertDescription::UnknownCA));
    assert!(matches!(
        recv_upper(&mut server_tls),
        Some(Event::Failed(Failure { code })) if code == expected
    ));
    assert!(recv_lower(&mut server_tls).is_none());
}

#[test]
fn plaintext_backpressure_preserves_data_and_normal_end_order() {
    let tight = Config {
        plaintext_octets: 256,
        record_octets: 32 * 1024,
        segment: 128,
        backing: 128,
    };
    let (mut tls, mut client) = make_pair(tight);
    let _ = pump_direct(&mut tls, &mut client);
    assert!(tls.session().is_some());

    let payload = vec![b'A'; 600];
    client.writer().write_all(&payload).expect("write payload");
    client.send_close_notify();

    let mut wire = Vec::new();
    while client.wants_write() {
        let _ = client.write_tls(&mut wire).expect("write_tls");
    }
    assert!(
        send_lower(
            &mut tls,
            Event::Data {
                span: Octets::new(wire),
            },
        )
        .is_ok()
    );
    // Plaintext queue is at capacity before EOF arrives; Room<Up<Event>> must be false
    // and further Data from below is refused without losing bytes.
    assert!(!Room::<Up<Event<Vec<u8>>>>::room(&tls));
    let Err(Event::Data { span: returned }) = send_lower(
        &mut tls,
        Event::Data {
            span: Octets::new(vec![0u8; 4]),
        },
    ) else {
        panic!("Data must be refused under plaintext backpressure");
    };
    assert_eq!(returned.bytes(), &[0u8; 4]);
    assert!(send_lower(&mut tls, Event::Ended(ReceiveEnd::Normal)).is_ok());

    let mut got = Vec::new();
    let mut end = None;
    while let Some(ev) = recv_upper(&mut tls) {
        match ev {
            Event::Data { span } => got.extend_from_slice(span.bytes()),
            Event::Ended(kind) => end = Some(kind),
            _ => panic!("unexpected event during backpressure drain"),
        }
    }
    assert_eq!(got, payload);
    assert!(matches!(end, Some(ReceiveEnd::Normal)));
}

#[test]
fn write_finished_and_closed_wait_until_last_tls_record_leaves() {
    let (mut tls, mut client) = make_pair(default_config());
    let _ = pump_direct(&mut tls, &mut client);

    assert!(
        send_upper(
            &mut tls,
            Command::Write {
                span: Octets::new(b"queued-record".to_vec()),
            },
        )
        .is_ok()
    );
    send_control(&mut tls, Control::Close);

    assert!(send_lower(&mut tls, Event::WriteFinished).is_ok());
    assert!(
        recv_upper(&mut tls).is_none(),
        "WriteFinished must not surface before TLS records leave down_queue"
    );

    let mut saw_close = false;
    while let Some(cmd) = recv_lower(&mut tls) {
        if matches!(cmd, Command::Close) {
            saw_close = true;
        }
    }
    assert!(saw_close);
    assert!(matches!(recv_upper(&mut tls), Some(Event::WriteFinished)));

    assert!(send_lower(&mut tls, Event::Closed).is_ok());
    assert!(matches!(recv_upper(&mut tls), Some(Event::Closed)));
}

#[test]
fn record_backpressure_refuses_write_without_losing_span_while_accepting_control() {
    let tight = Config {
        plaintext_octets: 16 * 1024,
        record_octets: 512,
        segment: 256,
        backing: 256,
    };
    let (mut tls, mut client) = make_pair(tight);
    let _ = pump_direct(&mut tls, &mut client);
    assert!(tls.session().is_some());

    // Fill down_queue past the remaining room threshold.
    assert!(
        send_upper(
            &mut tls,
            Command::Write {
                span: Octets::new(vec![b'x'; 256]),
            },
        )
        .is_ok()
    );
    assert!(!Room::<Down<Command<Vec<u8>>>>::room(&tls));

    // A refused Write returns its exact span untouched.
    let Err(Command::Write { span: returned }) = send_upper(
        &mut tls,
        Command::Write {
            span: Octets::new(b"kept".to_vec()),
        },
    ) else {
        panic!("Write must be refused under record backpressure");
    };
    assert_eq!(returned.bytes(), b"kept");

    // Control is still accepted even when data room is full.
    assert!(Room::<Down<Control>>::room(&tls));
    send_control(&mut tls, Control::FinishWrite);

    let (controls, client_got) = pump_direct(&mut tls, &mut client);
    assert_eq!(client_got, vec![b'x'; 256]);
    assert_eq!(controls.len(), 1);
    assert!(matches!(controls[0], Command::FinishWrite));
}

#[test]
fn mid_handshake_eof_emits_truncated_without_data() {
    let (mut tls, _client) = make_pair(default_config());
    assert!(tls.session().is_none());
    assert!(send_lower(&mut tls, Event::Ended(ReceiveEnd::Normal)).is_ok());
    assert!(matches!(
        recv_upper(&mut tls),
        Some(Event::Ended(ReceiveEnd::Truncated))
    ));
    assert!(tls.session().is_none());
}

struct MockTcpSocket {
    rx: VecDeque<u8>,
    tx: VecDeque<u8>,
    peer_fin: bool,
    local_fin: bool,
    aborted: bool,
}

impl MockTcpSocket {
    const fn new() -> Self {
        Self {
            rx: VecDeque::new(),
            tx: VecDeque::new(),
            peer_fin: false,
            local_fin: false,
            aborted: false,
        }
    }
}

impl TcpSocketFacade for MockTcpSocket {
    fn recv_ready(&self) -> usize {
        self.rx.len()
    }

    fn recv_data(&mut self, buf: &mut [u8]) -> RecvOutcome {
        if self.aborted {
            return RecvOutcome::Reset;
        }
        if !self.rx.is_empty() {
            let n = buf.len().min(self.rx.len());
            for slot in &mut buf[..n] {
                *slot = self.rx.pop_front().expect("non-empty");
            }
            return RecvOutcome::Data(n);
        }
        if self.peer_fin {
            RecvOutcome::Finished
        } else {
            RecvOutcome::Empty
        }
    }

    fn send_data(&mut self, data: &[u8]) -> SendOutcome {
        if self.aborted || self.local_fin {
            return SendOutcome::Closed;
        }
        self.tx.extend(data);
        SendOutcome::Sent(data.len())
    }

    fn close(&mut self) {
        self.local_fin = true;
    }

    fn abort(&mut self) {
        self.aborted = true;
    }

    fn is_closed(&self) -> bool {
        self.aborted || (self.local_fin && self.peer_fin && self.rx.is_empty())
    }
}

struct TestHead {
    octets: Vec<u8>,
    fields: Vec<Field>,
}

impl TestHead {
    fn new(reason: &[u8]) -> (Self, Span) {
        let mut head = Self {
            octets: Vec::new(),
            fields: Vec::new(),
        };
        let reason_span = head.push_bytes(reason);
        (head, reason_span)
    }

    fn push_bytes(&mut self, bytes: &[u8]) -> Span {
        let start = self.octets.len();
        self.octets.extend_from_slice(bytes);
        Span {
            start,
            end: self.octets.len(),
        }
    }

    fn push_field(&mut self, name: &[u8], value: &[u8]) {
        let name = self.push_bytes(name);
        let value = self.push_bytes(value);
        self.fields.push(Field { name, value });
    }
}

impl Head for TestHead {
    fn octets(&self) -> &[u8] {
        &self.octets
    }

    fn fields(&self) -> usize {
        self.fields.len()
    }

    fn field(&self, index: usize) -> Option<Field> {
        self.fields.get(index).copied()
    }
}

const TEST_LIMITS: Limits = Limits {
    max_target: 1024,
    max_header: 2048,
    max_method: 16,
    max_trailer: 512,
    max_field_line: 2048,
    max_status_line: 512,
};
const TEST_HEAD: usize =
    TEST_LIMITS.max_method + TEST_LIMITS.max_target + TEST_LIMITS.max_header + 19;
const TEST_LINES: usize = TEST_LIMITS.max_header / 3 + 1;

type TestHttp1 = Http1<Vec<u8>, TestHead, TEST_HEAD, TEST_LINES, 4, 16, 16, proto::Known, NoClock>;

fn make_http1_server() -> TestHttp1 {
    let config = HttpConfig {
        decoder: proto::Config {
            limits: TEST_LIMITS,
            max_content: 1024 * 1024,
        },
        idle_timeout: None,
        continue_wait: 0,
        peer_known_11: true,
        user_octets: 16 * 1024,
        transport_octets: 16 * 1024,
        piece: 4096,
        stream_segment: 4096,
        stream_backing: 4096,
        failed_pipeline: false,
    };
    Http1::new(config, true, proto::Known, NoClock).expect("http1 server")
}

fn pump_client_socket(
    client: &mut ClientConnection,
    sock: &mut MockTcpSocket,
    out_plain: &mut Vec<u8>,
) {
    while client.wants_write() {
        let mut out = Vec::new();
        let n = client.write_tls(&mut out).expect("client write_tls");
        if n == 0 {
            break;
        }
        sock.rx.extend(&out);
    }
    while !sock.tx.is_empty() {
        let bytes: Vec<u8> = sock.tx.drain(..).collect();
        let mut cursor = Cursor::new(bytes.as_slice());
        while (cursor.position() as usize) < bytes.len() {
            let n = client.read_tls(&mut cursor).expect("client read_tls");
            if n == 0 {
                break;
            }
            client.process_new_packets().expect("client packets");
        }
    }
    let mut scratch = [0u8; 4096];
    loop {
        match client.reader().read(&mut scratch) {
            Ok(0) => break,
            Ok(n) => out_plain.extend_from_slice(&scratch[..n]),
            Err(err) if err.kind() == io::ErrorKind::WouldBlock => break,
            Err(err) => panic!("client read error: {err}"),
        }
    }
}

fn step_http_over_tls(
    engine: &mut TestHttp1,
    tls: &mut TlsServer<Vec<u8>, VecMake>,
    now: Time,
    responses_sent: &mut usize,
) {
    let _ = SM::<Down<Command<Vec<u8>>>>::step(tls, now, engine);
    if Room::<Up<Event<Vec<u8>>>>::room(engine) && Holds::<Up<Event<Vec<u8>>>>::holds(tls) {
        let _ = SM::<Up<Event<Vec<u8>>>>::step(engine, now, tls);
    }
    while let Some(Up(ev)) = Source::<Up<HttpEvent<Vec<u8>>>>::next(engine) {
        if let HttpEvent::EndMessage { number, .. } = ev {
            *responses_sent += 1;
            let body: &[u8] = if *responses_sent == 1 {
                b"page-one"
            } else {
                b"page-two"
            };
            let (mut head, reason) = TestHead::new(b"OK");
            head.push_field(b"Content-Length", body.len().to_string().as_bytes());
            let cmds = [
                Down(HttpCommand::Process(number)),
                Down(HttpCommand::Response {
                    head,
                    context: ResponseContext {
                        get_length: None,
                        upgrade_acceptable: Span { start: 0, end: 0 },
                        client_needs_downgrade: false,
                    },
                    version: Version { major: 1, minor: 1 },
                    status: 200,
                    reason,
                    room: vec![0u8; 512],
                    kind: BodyKind::Length(body.len() as u64),
                    drain: false,
                }),
                Down(HttpCommand::Content(Octets::new(body.to_vec()))),
                Down(HttpCommand::Finish),
                Down(HttpCommand::Processed(number)),
            ];
            let mut iter = fictionet_codec::FromIter(cmds.into_iter());
            let _ = SM::<Down<HttpCommand<Vec<u8>, TestHead>>>::step(engine, now, &mut iter);
        }
    }
    let _ = SM::<Down<Command<Vec<u8>>>>::step(tls, now, engine);
}

#[test]
fn http1_server_runs_unchanged_over_tls_server_and_socket_stream_for_two_requests() {
    let (mut tls, mut client) = make_pair(default_config());
    let mut stream: SocketStream<Vec<u8>, 16> =
        SocketStream::new(32 * 1024, 4096, 4096).expect("socket stream");
    let mut sock = MockTcpSocket::new();
    let mut make = VecMake;
    let mut http: Option<TestHttp1> = None;
    let mut responses_sent = 0usize;
    let mut client_responses = Vec::new();
    let now = Time(1);

    client
        .writer()
        .write_all(b"GET /one HTTP/1.1\r\nHost: example.test\r\n\r\n")
        .expect("req 1");

    let mut second_sent = false;
    for _ in 0..128 {
        pump_client_socket(&mut client, &mut sock, &mut client_responses);

        let _ = stream.drive(&mut sock, &mut make);
        pump_lower_stream(&mut tls, &mut stream, now);
        let _ = stream.drive(&mut sock, &mut make);

        if http.is_none()
            && let Some(session) = tls.session()
        {
            assert_eq!(session.alpn_protocol(), Some(&b"http/1.1"[..]));
            assert_eq!(session.server_name(), Some("example.test"));
            http = Some(make_http1_server());
        }

        if let Some(engine) = http.as_mut() {
            step_http_over_tls(engine, &mut tls, now, &mut responses_sent);
        }

        pump_lower_stream(&mut tls, &mut stream, now);
        let _ = stream.drive(&mut sock, &mut make);

        let text = String::from_utf8_lossy(&client_responses);
        if !second_sent && text.contains("page-one") {
            second_sent = true;
            client
                .writer()
                .write_all(b"GET /two HTTP/1.1\r\nHost: example.test\r\nConnection: close\r\n\r\n")
                .expect("req 2");
        }
        if second_sent && text.contains("page-two") {
            break;
        }
    }

    let text = String::from_utf8_lossy(&client_responses);
    assert!(text.contains("HTTP/1.1 200"), "missing first 200: {text}");
    assert!(text.contains("page-one"), "missing page-one: {text}");
    assert!(text.contains("page-two"), "missing page-two: {text}");
    assert_eq!(responses_sent, 2);
}

fn handshake_done(config: Config) -> (TlsServer<Vec<u8>, VecMake>, ClientConnection) {
    let (mut tls, mut client) = make_pair(config);
    let _ = pump_direct(&mut tls, &mut client);
    assert!(tls.session().is_some(), "handshake did not complete");
    (tls, client)
}

#[test]
fn large_upload_under_tight_plaintext_budget_delivers_all_bytes() {
    let tight = Config {
        plaintext_octets: 256,
        record_octets: 64 * 1024,
        segment: 256,
        backing: 64 * 1024,
    };
    let (mut tls, mut client) = handshake_done(tight);
    let payload: Vec<u8> = (0..40 * 1024).map(|i| (i % 251) as u8).collect();
    client.writer().write_all(&payload).expect("write");
    client.send_close_notify();
    let mut wire = Vec::new();
    while client.wants_write() {
        let _ = client.write_tls(&mut wire).expect("write_tls");
    }
    let mut got = Vec::new();
    let mut end = None;
    let mut failed = None;
    let mut pull = |tls: &mut TlsServer<Vec<u8>, VecMake>, got: &mut Vec<u8>| -> bool {
        match recv_upper(tls) {
            Some(Event::Data { span }) => {
                got.extend_from_slice(span.bytes());
                true
            }
            Some(Event::Ended(k)) => {
                end = Some(k);
                true
            }
            Some(Event::Failed(f)) => {
                failed = Some(f.code);
                true
            }
            Some(_) => true,
            None => false,
        }
    };
    for chunk in wire.chunks(1024) {
        let mut span = Octets::new(chunk.to_vec());
        loop {
            match send_lower(&mut tls, Event::Data { span }) {
                Ok(()) => break,
                Err(Event::Data { span: back }) => {
                    span = back;
                    assert!(
                        pull(&mut tls, &mut got),
                        "stuck: refused and nothing to pull"
                    );
                }
                Err(_) => unreachable!(),
            }
        }
    }
    let _ = send_lower(&mut tls, Event::Ended(ReceiveEnd::Normal));
    while pull(&mut tls, &mut got) {}
    assert_eq!(failed, None, "spurious failure under backpressure");
    assert_eq!(got.len(), payload.len());
    assert_eq!(got, payload);
    assert!(matches!(end, Some(ReceiveEnd::Normal)));
}

#[test]
fn no_busy_wake_after_bytes_following_close_notify() {
    let (mut tls, mut client) = handshake_done(default_config());
    client.send_close_notify();
    let _ = pump_direct(&mut tls, &mut client);
    assert!(
        send_lower(
            &mut tls,
            Event::Data {
                span: Octets::new(vec![0x17, 0x03, 0x03, 0x00, 0x01, 0x00]),
            },
        )
        .is_ok()
    );
    assert!(send_lower(&mut tls, Event::Ended(ReceiveEnd::Normal)).is_ok());
    while recv_upper(&mut tls).is_some() {}
    while recv_lower(&mut tls).is_some() {}
    assert_eq!(
        Wake::wake(&tls),
        None,
        "wake stays due with nothing that can progress"
    );
}

#[test]
fn failed_code_equals_alert_sent() {
    let (mut tls, _client) = make_pair(default_config());
    assert!(
        send_lower(
            &mut tls,
            Event::Data {
                span: Octets::new(vec![0x17, 0x03, 0x03, 0x00, 0x01, 0x00]),
            },
        )
        .is_ok()
    );
    let mut down = Vec::new();
    while let Some(c) = recv_lower(&mut tls) {
        if let Command::Write { span } = c {
            down.extend_from_slice(span.bytes());
        }
    }
    assert!(
        down.len() >= 7 && down[0] == 0x15,
        "no plaintext alert down: {down:?}"
    );
    let sent = u64::from(down[6]);
    let up = match recv_upper(&mut tls) {
        Some(Event::Failed(f)) => f.code,
        other => panic!("no Failed: {}", other.is_some()),
    };
    assert_eq!(up, sent, "Failed code {up} differs from alert sent {sent}");
}

#[test]
fn empty_lower_data_span_is_ignored_without_eof_or_busy_wake() {
    let (mut tls, mut client) = make_pair(default_config());
    assert!(
        send_lower(
            &mut tls,
            Event::Data {
                span: Octets::new(Vec::new()),
            },
        )
        .is_ok()
    );
    assert_eq!(Wake::wake(&tls), None);
    assert!(recv_upper(&mut tls).is_none());

    let _ = pump_direct(&mut tls, &mut client);
    assert!(tls.session().is_some());

    assert!(
        send_lower(
            &mut tls,
            Event::Data {
                span: Octets::new(Vec::new()),
            },
        )
        .is_ok()
    );
    assert_eq!(Wake::wake(&tls), None);
    assert!(recv_upper(&mut tls).is_none());

    client.writer().write_all(b"still-alive").expect("write");
    let _ = pump_direct(&mut tls, &mut client);
    let mut got = Vec::new();
    while let Some(Event::Data { span }) = recv_upper(&mut tls) {
        got.extend_from_slice(span.bytes());
    }
    assert_eq!(got, b"still-alive");
    assert_eq!(Wake::wake(&tls), None);
}

fn drain_client_wire(client: &mut ClientConnection) -> Vec<u8> {
    let mut wire = Vec::new();
    while client.wants_write() {
        let _ = client.write_tls(&mut wire).expect("client write_tls");
    }
    wire
}

fn drain_server_wire(tls: &mut TlsServer<Vec<u8>, VecMake>) -> Vec<u8> {
    let mut out = Vec::new();
    while let Some(cmd) = recv_lower(tls) {
        if let Command::Write { span } = cmd {
            out.extend_from_slice(span.bytes());
        }
    }
    out
}

fn client_received_alert(client: &mut ClientConnection, wire: &[u8]) -> Option<AlertDescription> {
    let mut cursor = Cursor::new(wire);
    while (cursor.position() as usize) < wire.len() {
        let n = client.read_tls(&mut cursor).ok()?;
        if n == 0 {
            return None;
        }
        match client.process_new_packets() {
            Ok(_) => {}
            Err(rustls::Error::AlertReceived(desc)) => return Some(desc),
            Err(other) => panic!("client failed without an alert: {other:?}"),
        }
    }
    None
}

fn drain_upper_failures(tls: &mut TlsServer<Vec<u8>, VecMake>) -> Vec<u64> {
    let mut failed = Vec::new();
    while let Some(ev) = recv_upper(tls) {
        if let Event::Failed(f) = ev {
            failed.push(f.code);
        }
    }
    failed
}

#[test]
fn handshake_decrypt_failure_code_equals_alert_sent() {
    let (mut tls, mut client) = make_pair(default_config());
    let hello = drain_client_wire(&mut client);
    assert!(
        send_lower(
            &mut tls,
            Event::Data {
                span: Octets::new(hello),
            },
        )
        .is_ok()
    );
    let mut down = drain_server_wire(&mut tls);
    assert!(!down.is_empty(), "server flight");
    let mut bogus = vec![0x17, 0x03, 0x03, 0x00, 0x20];
    bogus.extend([0x5a; 32]);
    assert!(
        send_lower(
            &mut tls,
            Event::Data {
                span: Octets::new(bogus),
            },
        )
        .is_ok()
    );
    down.extend(drain_server_wire(&mut tls));
    let sent = client_received_alert(&mut client, &down).expect("client must receive the alert");
    let failed = drain_upper_failures(&mut tls);
    assert_eq!(
        failed,
        vec![u64::from(u8::from(sent))],
        "alert sent down was {sent:?}"
    );
}

#[test]
fn handshake_warning_alert_code_equals_alert_sent() {
    let (mut tls, mut client) = make_pair(default_config());
    let hello = drain_client_wire(&mut client);
    assert!(
        send_lower(
            &mut tls,
            Event::Data {
                span: Octets::new(hello),
            },
        )
        .is_ok()
    );
    let mut down = drain_server_wire(&mut tls);
    let alert = vec![0x15, 0x03, 0x03, 0x00, 0x02, 0x01, 0x00];
    assert!(
        send_lower(
            &mut tls,
            Event::Data {
                span: Octets::new(alert),
            },
        )
        .is_ok()
    );
    down.extend(drain_server_wire(&mut tls));
    let sent = client_received_alert(&mut client, &down).expect("client must receive the alert");
    let failed = drain_upper_failures(&mut tls);
    assert_eq!(
        failed,
        vec![u64::from(u8::from(sent))],
        "alert sent down was {sent:?}"
    );
}

#[test]
fn no_busy_wake_on_writes_before_handshake() {
    let (mut tls, _client) = make_pair(default_config());
    let mut accepted = 0;
    for _ in 0..40 {
        match send_upper(
            &mut tls,
            Command::Write {
                span: Octets::new(vec![b'x'; 4096]),
            },
        ) {
            Ok(()) => accepted += 1,
            Err(_) => break,
        }
    }
    let _ = drain_server_wire(&mut tls);
    assert_eq!(
        Wake::wake(&tls),
        None,
        "wake due with nothing that can move (accepted {accepted} writes of 4096)"
    );
}

#[test]
fn pre_handshake_buffered_writes_deliver_after_handshake() {
    let (mut tls, mut client) = make_pair(default_config());
    let mut accepted = 0usize;
    for i in 0..40u8 {
        match send_upper(
            &mut tls,
            Command::Write {
                span: Octets::new(vec![i; 4096]),
            },
        ) {
            Ok(()) => accepted += 1,
            Err(_) => break,
        }
    }
    assert!(accepted > 0);
    assert_eq!(Wake::wake(&tls), None);

    let mut received = Vec::new();
    for _ in 0..200 {
        let mut progress = false;
        let wire = drain_client_wire(&mut client);
        if !wire.is_empty() {
            assert!(
                send_lower(
                    &mut tls,
                    Event::Data {
                        span: Octets::new(wire),
                    },
                )
                .is_ok()
            );
            progress = true;
        }
        if let Some(Command::Write { span }) = recv_lower(&mut tls) {
            let mut cur = Cursor::new(span.bytes());
            while (cur.position() as usize) < span.len() {
                let n = client.read_tls(&mut cur).expect("client read_tls");
                if n == 0 {
                    break;
                }
                let _ = client.process_new_packets().expect("client process");
                let mut buf = [0u8; 4096];
                while let Ok(k) = client.reader().read(&mut buf) {
                    if k == 0 {
                        break;
                    }
                    received.extend_from_slice(&buf[..k]);
                }
            }
            progress = true;
        }
        if !progress {
            break;
        }
    }
    assert_eq!(received.len(), accepted * 4096);
    assert_eq!(Wake::wake(&tls), None);
}

#[derive(Clone)]
struct ControlledMake {
    mode: Arc<std::sync::atomic::AtomicU8>,
}

const ALLOC_NORMAL: u8 = 0;
const ALLOC_NONE: u8 = 1;
const ALLOC_OVERLONG: u8 = 2;

impl MakeBuffer<Vec<u8>> for ControlledMake {
    fn alloc(&mut self, len: usize) -> Option<Vec<u8>> {
        match self.mode.load(std::sync::atomic::Ordering::SeqCst) {
            ALLOC_NONE => None,
            ALLOC_OVERLONG => Some(vec![0u8; len + 1024]),
            _ => Some(vec![0u8; len]),
        }
    }
}

fn step_controlled_handshake(
    tls: &mut TlsServer<Vec<u8>, ControlledMake>,
    client: &mut ClientConnection,
) {
    for _ in 0..32 {
        while let Some(Down(cmd)) = Source::<Down<Command<Vec<u8>>>>::next(tls) {
            if let Command::Write { span } = cmd {
                let mut cur = Cursor::new(span.bytes());
                let _ = client.read_tls(&mut cur).expect("read");
                let _ = client.process_new_packets().expect("process");
            }
        }
        let wire = drain_client_wire(client);
        if wire.is_empty() {
            break;
        }
        let mut s = One::new(Up(Event::Data {
            span: Octets::new(wire),
        }));
        let _ = SM::<Up<Event<Vec<u8>>>>::step(tls, Time(2), &mut s);
    }
}

#[test]
fn allocator_none_stalls_without_busy_wake_and_recovers() {
    use std::sync::atomic::{AtomicU8, Ordering};

    let (server_cfg, client_cfg) = tls_configs();
    let mode = Arc::new(AtomicU8::new(ALLOC_NONE));
    let mut tls = TlsServer::new(
        &server_cfg,
        default_config(),
        ControlledMake {
            mode: Arc::clone(&mode),
        },
    )
    .expect("valid config");
    let mut client = ClientConnection::new(
        client_cfg,
        ServerName::try_from("example.test").expect("sni"),
    )
    .expect("client");

    // Outbound stall: ClientHello triggers server flight, but allocator returns None.
    let hello = drain_client_wire(&mut client);
    let mut one = One::new(Up(Event::Data {
        span: Octets::new(hello),
    }));
    let _ = SM::<Up<Event<Vec<u8>>>>::step(&mut tls, Time(0), &mut one);
    assert!(one.is_empty());
    assert!(!Holds::<Down<Command<Vec<u8>>>>::holds(&tls));
    assert_eq!(Wake::wake(&tls), None);

    // Restore allocator and recover server flight.
    mode.store(ALLOC_NORMAL, Ordering::SeqCst);
    let mut empty = One::<Up<Event<Vec<u8>>>>(None);
    let _ = SM::<Up<Event<Vec<u8>>>>::step(&mut tls, Time(1), &mut empty);
    assert!(Holds::<Down<Command<Vec<u8>>>>::holds(&tls));
    step_controlled_handshake(&mut tls, &mut client);
    assert!(tls.session().is_some());

    // Inbound stall: client sends plaintext while allocator returns None.
    client
        .writer()
        .write_all(b"hello-after-stall")
        .expect("write");
    let app_wire = drain_client_wire(&mut client);
    mode.store(ALLOC_NONE, Ordering::SeqCst);
    let mut s = One::new(Up(Event::Data {
        span: Octets::new(app_wire),
    }));
    let _ = SM::<Up<Event<Vec<u8>>>>::step(&mut tls, Time(3), &mut s);
    assert!(!Holds::<Up<Event<Vec<u8>>>>::holds(&tls));
    assert_eq!(Wake::wake(&tls), None);

    // Restore allocator and recover the plaintext cleanly.
    mode.store(ALLOC_NORMAL, Ordering::SeqCst);
    let mut empty = One::<Up<Event<Vec<u8>>>>(None);
    let _ = SM::<Up<Event<Vec<u8>>>>::step(&mut tls, Time(4), &mut empty);
    let mut got = Vec::new();
    while let Some(Up(Event::Data { span })) = Source::<Up<Event<Vec<u8>>>>::next(&mut tls) {
        got.extend_from_slice(span.bytes());
    }
    assert_eq!(got, b"hello-after-stall");
    assert_eq!(Wake::wake(&tls), None);
}

#[test]
fn allocator_overlong_buffer_does_not_busy_wake() {
    use std::sync::atomic::{AtomicU8, Ordering};

    let (server_cfg, client_cfg) = tls_configs();
    let mode = Arc::new(AtomicU8::new(ALLOC_OVERLONG));
    let mut tls = TlsServer::new(
        &server_cfg,
        default_config(),
        ControlledMake {
            mode: Arc::clone(&mode),
        },
    )
    .expect("valid config");
    let mut client = ClientConnection::new(
        client_cfg,
        ServerName::try_from("example.test").expect("sni"),
    )
    .expect("client");

    let hello = drain_client_wire(&mut client);
    let mut one = One::new(Up(Event::Data {
        span: Octets::new(hello),
    }));
    let _ = SM::<Up<Event<Vec<u8>>>>::step(&mut tls, Time(0), &mut one);
    assert!(!Holds::<Down<Command<Vec<u8>>>>::holds(&tls));
    assert_eq!(
        Wake::wake(&tls),
        None,
        "must not busy-wake when allocator returns over-long buffer"
    );

    // Stepping with an empty source while allocator still returns over-long buffers stays quiet.
    let mut empty = One::<Up<Event<Vec<u8>>>>(None);
    assert_eq!(
        SM::<Up<Event<Vec<u8>>>>::step(&mut tls, Time(1), &mut empty),
        None
    );
    assert_eq!(Wake::wake(&tls), None);
    let _ = mode.load(Ordering::SeqCst);
}

#[test]
fn tls12_encrypted_alert_code_equals_alert_sent() {
    let provider = test_provider();
    let (cert, key) = test_cert_and_key();
    let server_cfg = Arc::new(
        ServerConfig::builder_with_provider(Arc::clone(&provider))
            .with_protocol_versions(&[&rustls::version::TLS12])
            .expect("tls12")
            .with_no_client_auth()
            .with_single_cert(vec![cert], key)
            .expect("cert"),
    );
    let client_cfg = Arc::new(
        ClientConfig::builder_with_provider(provider)
            .with_protocol_versions(&[&rustls::version::TLS12])
            .expect("tls12")
            .dangerous()
            .with_custom_certificate_verifier(Arc::new(AcceptAnyCert))
            .with_no_client_auth(),
    );
    let mut tls = TlsServer::new(&server_cfg, default_config(), VecMake).expect("valid config");
    let mut client = ClientConnection::new(
        client_cfg,
        ServerName::try_from("example.test").expect("sni"),
    )
    .expect("client");

    let _ = pump_direct(&mut tls, &mut client);
    assert!(tls.session().is_some());

    // Tampered TLS 1.2 encrypted application-data record triggers encrypted BadRecordMac.
    let mut bogus = vec![0x17, 0x03, 0x03, 0x00, 0x20];
    bogus.extend([0x5a; 32]);
    assert!(
        send_lower(
            &mut tls,
            Event::Data {
                span: Octets::new(bogus),
            },
        )
        .is_ok()
    );
    let down = drain_server_wire(&mut tls);
    let sent =
        client_received_alert(&mut client, &down).expect("client must receive TLS 1.2 alert");
    let failed = drain_upper_failures(&mut tls);
    assert_eq!(
        failed,
        vec![u64::from(u8::from(sent))],
        "TLS 1.2 encrypted alert sent down was {sent:?}"
    );
}
