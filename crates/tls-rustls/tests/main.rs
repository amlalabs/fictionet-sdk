//! Integration tests for `fictionet-tls-rustls`: every row of the byte-stream
//! close and failure mapping against a real `rustls::ClientConnection`, plus
//! `fictionet-engine-http1` running unchanged over `TlsServer` over `SocketStream`.

use std::collections::VecDeque;
use std::io::{self, Cursor, Read, Write};
use std::sync::Arc;

use fictionet_codec::parse::Span;
use fictionet_core::{Time, byte_stream::octets::Octets};
use fictionet_crypto::{EcdsaP256Sha256, Random, Sign};
use fictionet_engine_http1::{
    Command as HttpCommand, Config as HttpConfig, Event as HttpEvent, Head, Http1, NoClock,
    ResponseContext,
};
use fictionet_interface_byte_stream::{
    Command, Control, Event, Failure, ReceiveEnd, Refusal, Refused,
    socket::{MakeBuffer, RecvOutcome, SendOutcome, SocketStream, TcpSocketFacade},
};
use fictionet_proto_http1::{
    http1 as proto,
    http1::{BodyKind, Field, Limits, Version},
};
use fictionet_tls_rustls::{BuildError, Builder, TlsClient, TlsServer, TlsStream};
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
    tls_configs_for(rustls::DEFAULT_VERSIONS)
}

fn tls_configs_for(
    versions: &[&'static rustls::SupportedProtocolVersion],
) -> (Arc<ServerConfig>, Arc<ClientConfig>) {
    let provider = test_provider();
    let (cert, key) = test_cert_and_key();
    let mut server = ServerConfig::builder_with_provider(Arc::clone(&provider))
        .with_protocol_versions(versions)
        .expect("protocol versions")
        .with_no_client_auth()
        .with_single_cert(vec![cert], key)
        .expect("server cert");
    server.alpn_protocols = vec![b"http/1.1".to_vec()];

    let mut client = ClientConfig::builder_with_provider(provider)
        .with_protocol_versions(versions)
        .expect("protocol versions")
        .dangerous()
        .with_custom_certificate_verifier(Arc::new(AcceptAnyCert))
        .with_no_client_auth();
    client.alpn_protocols = vec![b"http/1.1".to_vec()];
    (Arc::new(server), Arc::new(client))
}

type ServerBuilder<'a> = Builder<'a, Vec<u8>, VecMake, true>;

fn make_pair() -> (TlsServer<Vec<u8>, VecMake>, ClientConnection) {
    make_pair_with(|server| server)
}

/// `make_pair` with other sizes for the server.
fn make_pair_with(
    sizes: impl FnOnce(ServerBuilder<'_>) -> ServerBuilder<'_>,
) -> (TlsServer<Vec<u8>, VecMake>, ClientConnection) {
    let (server_cfg, client_cfg) = tls_configs();
    let client_conn = ClientConnection::new(
        client_cfg,
        ServerName::try_from("example.test").expect("sni"),
    )
    .expect("client conn");
    let tls = sizes(TlsServer::builder(&server_cfg, VecMake))
        .build()
        .expect("server");
    (tls, client_conn)
}

#[test]
fn build_refuses_sizes_that_do_not_fit_each_other() {
    let (server_cfg, _) = tls_configs();
    let refused = |sizes: fn(ServerBuilder<'_>) -> ServerBuilder<'_>| {
        matches!(
            sizes(TlsServer::builder(&server_cfg, VecMake)).build(),
            Err(BuildError::Sizes)
        )
    };
    assert!(refused(|server| server.segment_bytes(0)));
    assert!(refused(|server| server
        .segment_bytes(512)
        .plaintext_bytes(511)));
    assert!(refused(|server| server
        .segment_bytes(512)
        .record_bytes(511)));
    assert!(refused(|server| server
        .segment_bytes(512)
        .backing_bytes(511)));
    assert!(!refused(|server| {
        server
            .segment_bytes(512)
            .plaintext_bytes(512)
            .record_bytes(512)
            .backing_bytes(512)
    }));
}

#[test]
fn build_says_why_rustls_refused() {
    let (server_cfg, client_cfg) = tls_configs();
    let mut server_cfg = ServerConfig::clone(&server_cfg);
    server_cfg.max_fragment_size = Some(1);
    let mut client_cfg = ClientConfig::clone(&client_cfg);
    client_cfg.max_fragment_size = Some(1);
    let name = ServerName::try_from("example.test").expect("server name");
    let why = BuildError::Rustls(rustls::Error::BadMaxFragmentSize);
    assert_eq!(
        TlsServer::builder(&server_cfg, VecMake).build().err(),
        Some(why.clone())
    );
    assert_eq!(
        TlsClient::builder(&client_cfg, name, VecMake).build().err(),
        Some(why)
    );
}

fn relay<const FROM_SERVER: bool, const TO_SERVER: bool>(
    from: &mut TlsStream<Vec<u8>, VecMake, FROM_SERVER>,
    to: &mut TlsStream<Vec<u8>, VecMake, TO_SERVER>,
) -> bool {
    let mut moved = false;
    while to.event_room() {
        let Some(command) = from.give_command() else {
            break;
        };
        moved = true;
        match command {
            Command::Write { span } => assert!(to.take_event(Event::Data { span }).is_ok()),
            Command::FinishWrite | Command::Close => {
                assert!(to.take_event(Event::Ended(ReceiveEnd::Normal)).is_ok());
                assert!(from.take_event(Event::WriteFinished).is_ok());
                if matches!(command, Command::Close) {
                    assert!(from.take_event(Event::Closed).is_ok());
                }
            }
            Command::Abort => panic!("unexpected abort"),
        }
    }
    moved
}

#[test]
fn client_reports_the_alert_it_sends_when_the_certificate_is_untrusted() {
    let (server_config, _) = tls_configs_for(&[&rustls::version::TLS13]);
    let client_config = ClientConfig::builder_with_provider(test_provider())
        .with_protocol_versions(&[&rustls::version::TLS13])
        .expect("protocol versions")
        .with_root_certificates(rustls::RootCertStore::empty())
        .with_no_client_auth();
    let name = ServerName::try_from("example.test").expect("server name");
    let mut client = TlsClient::builder(&client_config, name, VecMake)
        .segment_bytes(37)
        .build()
        .expect("client");
    let mut server = TlsServer::builder(&server_config, VecMake)
        .segment_bytes(37)
        .build()
        .expect("server");
    client.pump();
    assert!(relay(&mut client, &mut server));
    assert!(relay(&mut server, &mut client));
    assert!(matches!(
        client.give_event(),
        Some(Event::Failed(Failure { code })) if code == u64::from(u8::from(AlertDescription::UnknownCA))
    ));
    assert!(client.session().is_none());
}

#[derive(Debug, Default, PartialEq, Eq)]
struct Received {
    bytes: Vec<u8>,
    ended: bool,
    finished: bool,
    closed: bool,
}

impl Received {
    fn drain<const SERVER: bool>(&mut self, side: &mut TlsStream<Vec<u8>, VecMake, SERVER>) {
        while let Some(event) = side.give_event() {
            match event {
                Event::Data { span } => {
                    assert!(!self.ended);
                    self.bytes.extend_from_slice(span.bytes());
                }
                Event::Ended(ReceiveEnd::Normal) => {
                    assert!(!self.ended);
                    self.ended = true;
                }
                Event::WriteFinished => {
                    assert!(!self.finished);
                    self.finished = true;
                }
                Event::Closed => {
                    assert!(self.finished && !self.closed);
                    self.closed = true;
                }
                _ => panic!("unexpected stream event"),
            }
        }
    }
}

fn settle_pair(
    client: &mut TlsClient<Vec<u8>, VecMake>,
    server: &mut TlsServer<Vec<u8>, VecMake>,
) -> (Received, Received) {
    let mut client_events = Received::default();
    let mut server_events = Received::default();
    for _ in 0..64 {
        client.pump();
        server.pump();
        let moved = relay(client, server) | relay(server, client);
        client_events.drain(client);
        server_events.drain(server);
        if !moved && !client.has_work() && !server.has_work() {
            return (client_events, server_events);
        }
    }
    panic!("the streams did not reach rest");
}

fn write_before_handshake<const SERVER: bool>(
    side: &mut TlsStream<Vec<u8>, VecMake, SERVER>,
    bytes: &[u8],
    end: Command<Vec<u8>>,
) {
    assert!(side.session().is_none());
    assert!(
        side.take_command(Command::Write {
            span: Octets::new(bytes.to_vec())
        })
        .is_ok()
    );
    assert!(side.take_command(end).is_ok());
}

#[test]
fn client_and_server_preserve_writes_when_the_handshake_is_still_running() {
    for (version, close) in [
        (&rustls::version::TLS12, false),
        (&rustls::version::TLS12, true),
        (&rustls::version::TLS13, false),
        (&rustls::version::TLS13, true),
    ] {
        let (server_cfg, client_cfg) = tls_configs_for(&[version]);
        let name = ServerName::try_from("example.test").expect("server name");
        let mut client = TlsClient::builder(&client_cfg, name, VecMake)
            .segment_bytes(37)
            .build()
            .expect("client");
        let mut server = TlsServer::builder(&server_cfg, VecMake)
            .segment_bytes(37)
            .build()
            .expect("server");
        let request = b"client write before handshake";
        let reply = b"server write before handshake";
        let end = if close {
            Command::Close
        } else {
            Command::FinishWrite
        };
        write_before_handshake(&mut client, request, end);
        if !close {
            write_before_handshake(&mut server, reply, Command::FinishWrite);
        }

        let (client_events, server_events) = settle_pair(&mut client, &mut server);
        assert_eq!(
            server.session().expect("server session").server_name(),
            Some("example.test")
        );
        assert_eq!(
            client.session().expect("client session").alpn_protocol(),
            Some(&b"http/1.1"[..])
        );

        assert_eq!(
            server_events,
            Received {
                bytes: request.to_vec(),
                ended: true,
                finished: !close,
                closed: false,
            },
        );
        assert_eq!(
            client_events,
            Received {
                bytes: if close { Vec::new() } else { reply.to_vec() },
                ended: !close,
                finished: true,
                closed: close,
            },
        );
    }
}

fn send_upper(
    tls: &mut TlsServer<Vec<u8>, VecMake>,
    cmd: Command<Vec<u8>>,
) -> Result<(), Refused<Vec<u8>>> {
    tls.take_command(cmd)
}

fn send_control(tls: &mut TlsServer<Vec<u8>, VecMake>, control: Control) {
    tls.take_control(control);
}

fn recv_upper(tls: &mut TlsServer<Vec<u8>, VecMake>) -> Option<Event<Vec<u8>>> {
    if !tls.holds_event() {
        return None;
    }
    tls.give_event()
}

fn send_lower(
    tls: &mut TlsServer<Vec<u8>, VecMake>,
    event: Event<Vec<u8>>,
) -> Result<(), Event<Vec<u8>>> {
    tls.take_event(event)
}

fn recv_lower(tls: &mut TlsServer<Vec<u8>, VecMake>) -> Option<Command<Vec<u8>>> {
    if !tls.holds_command() {
        return None;
    }
    tls.give_command()
}

fn pump_lower_stream<const N: usize>(
    tls: &mut TlsServer<Vec<u8>, VecMake>,
    stream: &mut SocketStream<Vec<u8>, N>,
) {
    stream_up(tls, stream);
    let mut left = N;
    while left > 0 && stream.command_room() {
        let Some(command) = tls.give_command() else {
            break;
        };
        assert!(stream.take(command).is_ok(), "the stream refused a command");
        left -= 1;
    }
    stream_up(tls, stream);
}

/// The stream's events into the server while it has room for any.
fn stream_up<const N: usize>(
    tls: &mut TlsServer<Vec<u8>, VecMake>,
    stream: &mut SocketStream<Vec<u8>, N>,
) {
    while tls.event_room() {
        let Some(event) = stream.give() else {
            break;
        };
        assert!(tls.take_event(event).is_ok(), "room for any event");
    }
}

fn pump_direct(
    tls: &mut TlsServer<Vec<u8>, VecMake>,
    client: &mut ClientConnection,
) -> (Vec<Command<Vec<u8>>>, Vec<u8>) {
    let mut down_controls = Vec::new();
    let mut client_plain = Vec::new();
    for _ in 0..64 {
        let mut moved = false;

        while client.wants_write() && tls.event_room() {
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
    let (mut tls, mut client) = make_pair();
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
    let (mut tls, mut client) = make_pair();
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
    let (mut tls, mut client) = make_pair();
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
    assert!(!tls.has_work());
}

#[test]
fn abort_sends_abort_down_immediately_without_close_notify() {
    let (mut tls, mut client) = make_pair();
    let _ = pump_direct(&mut tls, &mut client);

    assert!(send_upper(&mut tls, Command::Abort).is_ok());
    let first = recv_lower(&mut tls).expect("abort down");
    assert!(matches!(first, Command::Abort));
    assert!(recv_lower(&mut tls).is_none(), "no alert may follow Abort");

    assert!(send_lower(&mut tls, Event::Closed).is_ok());
    assert!(matches!(recv_upper(&mut tls), Some(Event::Closed)));
    assert!(recv_upper(&mut tls).is_none());
    assert!(!tls.has_work());
}

#[test]
fn lower_ended_without_close_notify_emits_truncated() {
    let (mut tls, mut client) = make_pair();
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
    let (mut tls, mut client) = make_pair();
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
        let (mut tls, mut client) = make_pair();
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
    let (mut tls, mut client) = make_pair();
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
    let mut server_tls = TlsServer::builder(&server_cfg, VecMake)
        .build()
        .expect("tls");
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
    let (mut tls, mut client) =
        make_pair_with(|server| server.plaintext_bytes(256).segment_bytes(128));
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
    assert!(!tls.event_room());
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
    let (mut tls, mut client) = make_pair();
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
    let (mut tls, mut client) =
        make_pair_with(|server| server.record_bytes(512).segment_bytes(256));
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
    assert!(!tls.command_room());

    // A refused Write returns its exact span untouched.
    let Err(Refused {
        command: Command::Write { span: returned },
        why: Refusal::Full,
    }) = send_upper(
        &mut tls,
        Command::Write {
            span: Octets::new(b"kept".to_vec()),
        },
    )
    else {
        panic!("Write must be refused under record backpressure");
    };
    assert_eq!(returned.bytes(), b"kept");

    // Control is still accepted even when data room is full.
    send_control(&mut tls, Control::FinishWrite);

    let (controls, client_got) = pump_direct(&mut tls, &mut client);
    assert_eq!(client_got, vec![b'x'; 256]);
    assert_eq!(controls.len(), 1);
    assert!(matches!(controls[0], Command::FinishWrite));
}

#[test]
fn mid_handshake_eof_emits_truncated_without_data() {
    let (mut tls, _client) = make_pair();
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

fn make_http1_server(now: Time) -> TestHttp1 {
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
        stream_segment: 8192,
        stream_backing: 8192,
        failed_pipeline: false,
    };
    Http1::new(now, config, true, proto::Known, NoClock).expect("http1 server")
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
    engine_down(engine, tls);
    while engine.room_below() {
        let Some(event) = tls.give_event() else {
            break;
        };
        assert!(engine.take_below(now, event).is_ok());
    }
    let _ = engine.step(now);
    while let Some(ev) = engine.give_above() {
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
                HttpCommand::Process(number),
                HttpCommand::Response {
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
                },
                HttpCommand::Content(Octets::new(body.to_vec())),
                HttpCommand::Finish,
                HttpCommand::Processed(number),
            ];
            for command in cmds {
                if !engine.room_above() {
                    break;
                }
                assert!(engine.take_above(now, command).is_ok());
            }
            let _ = engine.step(now);
        }
    }
    engine_down(engine, tls);
}

/// The engine's stream commands into the server while it has room.
fn engine_down(engine: &mut TestHttp1, tls: &mut TlsServer<Vec<u8>, VecMake>) {
    while tls.command_room() {
        let Some(command) = engine.give_below() else {
            break;
        };
        assert!(tls.take_command(command).is_ok(), "room for any command");
    }
}

#[test]
fn http1_server_runs_unchanged_over_tls_server_and_socket_stream_for_two_requests() {
    let (mut tls, mut client) = make_pair();
    let mut stream: SocketStream<Vec<u8>, 16> = SocketStream::builder(tls.largest_segment())
        .build()
        .expect("socket stream");
    let mut sock = MockTcpSocket::new();
    let mut make = VecMake;
    let mut http: Option<TestHttp1> = None;
    let mut responses_sent = 0usize;
    let mut client_responses = Vec::new();
    let now = Time::from_micros(1);

    client
        .writer()
        .write_all(b"GET /one HTTP/1.1\r\nHost: example.test\r\n\r\n")
        .expect("req 1");

    let mut second_sent = false;
    for _ in 0..128 {
        pump_client_socket(&mut client, &mut sock, &mut client_responses);

        let _ = stream.drive(&mut sock, &mut make);
        pump_lower_stream(&mut tls, &mut stream);
        let _ = stream.drive(&mut sock, &mut make);

        if http.is_none()
            && let Some(session) = tls.session()
        {
            assert_eq!(session.alpn_protocol(), Some(&b"http/1.1"[..]));
            assert_eq!(session.server_name(), Some("example.test"));
            http = Some(make_http1_server(now));
        }

        if let Some(engine) = http.as_mut() {
            step_http_over_tls(engine, &mut tls, now, &mut responses_sent);
        }

        pump_lower_stream(&mut tls, &mut stream);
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

fn handshake_done(
    sizes: impl FnOnce(ServerBuilder<'_>) -> ServerBuilder<'_>,
) -> (TlsServer<Vec<u8>, VecMake>, ClientConnection) {
    let (mut tls, mut client) = make_pair_with(sizes);
    let _ = pump_direct(&mut tls, &mut client);
    assert!(tls.session().is_some(), "handshake did not complete");
    (tls, client)
}

#[test]
fn large_upload_under_tight_plaintext_budget_delivers_all_bytes() {
    let (mut tls, mut client) = handshake_done(|server| {
        server
            .plaintext_bytes(256)
            .record_bytes(64 * 1024)
            .segment_bytes(256)
            .backing_bytes(64 * 1024)
    });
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
    let (mut tls, mut client) = handshake_done(|server| server);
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
    assert!(
        !tls.has_work(),
        "wake stays due with nothing that can progress"
    );
}

#[test]
fn failed_code_equals_alert_sent() {
    let (mut tls, _client) = make_pair();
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
    let (mut tls, mut client) = make_pair();
    assert!(
        send_lower(
            &mut tls,
            Event::Data {
                span: Octets::new(Vec::new()),
            },
        )
        .is_ok()
    );
    assert!(!tls.has_work());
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
    assert!(!tls.has_work());
    assert!(recv_upper(&mut tls).is_none());

    client.writer().write_all(b"still-alive").expect("write");
    let _ = pump_direct(&mut tls, &mut client);
    let mut got = Vec::new();
    while let Some(Event::Data { span }) = recv_upper(&mut tls) {
        got.extend_from_slice(span.bytes());
    }
    assert_eq!(got, b"still-alive");
    assert!(!tls.has_work());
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
    let (mut tls, mut client) = make_pair();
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
    let (mut tls, mut client) = make_pair();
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
    let (mut tls, _client) = make_pair();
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
    assert!(
        !tls.has_work(),
        "wake due with nothing that can move (accepted {accepted} writes of 4096)"
    );
}

#[test]
fn pre_handshake_buffered_writes_deliver_after_handshake() {
    let (mut tls, mut client) = make_pair();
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
    assert!(!tls.has_work());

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
    assert!(!tls.has_work());
}

#[test]
fn pre_handshake_write_and_finish_deliver_before_close_notify() {
    let (mut tls, mut client) = make_pair();
    let payload = b"before-handshake-finish";
    assert!(
        send_upper(
            &mut tls,
            Command::Write {
                span: Octets::new(payload.to_vec()),
            },
        )
        .is_ok()
    );
    assert!(send_upper(&mut tls, Command::FinishWrite).is_ok());

    assert!(
        recv_lower(&mut tls).is_none(),
        "no close_notify or FinishWrite may go down before the handshake finishes"
    );
    assert!(!tls.has_work());
    assert!(recv_upper(&mut tls).is_none());

    let (controls, client_got) = pump_direct(&mut tls, &mut client);
    assert_eq!(client_got, payload);
    assert_eq!(controls.len(), 1);
    assert!(matches!(controls[0], Command::FinishWrite));
    assert!(recv_upper(&mut tls).is_none());

    let mut tmp = [0u8; 8];
    assert_eq!(client.reader().read(&mut tmp).expect("eof"), 0);

    assert!(send_lower(&mut tls, Event::WriteFinished).is_ok());
    assert!(matches!(recv_upper(&mut tls), Some(Event::WriteFinished)));
    assert!(recv_upper(&mut tls).is_none());
}

#[test]
fn pre_handshake_write_and_close_deliver_before_close_notify() {
    let (mut tls, mut client) = make_pair();
    let payload = b"before-handshake-close";
    assert!(
        send_upper(
            &mut tls,
            Command::Write {
                span: Octets::new(payload.to_vec()),
            },
        )
        .is_ok()
    );
    assert!(send_upper(&mut tls, Command::Close).is_ok());

    assert!(
        recv_lower(&mut tls).is_none(),
        "no close_notify or Close may go down before the handshake finishes"
    );
    assert!(!tls.has_work());
    assert!(recv_upper(&mut tls).is_none());

    let (controls, client_got) = pump_direct(&mut tls, &mut client);
    assert_eq!(client_got, payload);
    assert_eq!(controls.len(), 1);
    assert!(matches!(controls[0], Command::Close));

    let mut tmp = [0u8; 8];
    assert_eq!(client.reader().read(&mut tmp).expect("eof"), 0);

    assert!(send_lower(&mut tls, Event::WriteFinished).is_ok());
    assert!(send_lower(&mut tls, Event::Closed).is_ok());
    assert!(matches!(recv_upper(&mut tls), Some(Event::WriteFinished)));
    assert!(matches!(recv_upper(&mut tls), Some(Event::Closed)));
    assert!(recv_upper(&mut tls).is_none());
}

#[test]
fn pre_handshake_close_disposes_after_peer_truncation() {
    let (mut tls, _client) = make_pair();
    assert!(
        send_upper(
            &mut tls,
            Command::Write {
                span: Octets::new(b"unsent".to_vec()),
            },
        )
        .is_ok()
    );
    assert!(send_upper(&mut tls, Command::Close).is_ok());
    assert!(recv_lower(&mut tls).is_none());

    assert!(send_lower(&mut tls, Event::Ended(ReceiveEnd::Normal)).is_ok());
    assert!(matches!(
        recv_upper(&mut tls),
        Some(Event::Ended(ReceiveEnd::Truncated))
    ));
    assert!(matches!(recv_lower(&mut tls), Some(Command::Close)));
    assert!(recv_lower(&mut tls).is_none());

    assert!(send_lower(&mut tls, Event::WriteFinished).is_ok());
    assert!(
        recv_upper(&mut tls).is_none(),
        "WriteFinished must not surface when accepted writes never left"
    );
    assert!(send_lower(&mut tls, Event::Closed).is_ok());
    assert!(matches!(recv_upper(&mut tls), Some(Event::Closed)));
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
        while let Some(cmd) = tls.give_command() {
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
        let _ = tls.take_event(Event::Data {
            span: Octets::new(wire),
        });
    }
}

#[test]
fn allocator_none_stalls_without_busy_wake_and_recovers() {
    use std::sync::atomic::{AtomicU8, Ordering};

    let (server_cfg, client_cfg) = tls_configs();
    let mode = Arc::new(AtomicU8::new(ALLOC_NONE));
    let mut tls = TlsServer::builder(
        &server_cfg,
        ControlledMake {
            mode: Arc::clone(&mode),
        },
    )
    .build()
    .expect("server");
    let mut client = ClientConnection::new(
        client_cfg,
        ServerName::try_from("example.test").expect("sni"),
    )
    .expect("client");

    // Outbound stall: ClientHello triggers server flight, but allocator returns None.
    let hello = drain_client_wire(&mut client);
    assert!(
        tls.take_event(Event::Data {
            span: Octets::new(hello),
        })
        .is_ok()
    );
    assert!(!tls.holds_command());
    assert!(!tls.has_work());

    // Restore allocator and recover server flight.
    mode.store(ALLOC_NORMAL, Ordering::SeqCst);
    tls.pump();
    assert!(tls.holds_command());
    step_controlled_handshake(&mut tls, &mut client);
    assert!(tls.session().is_some());

    // Inbound stall: client sends plaintext while allocator returns None.
    client
        .writer()
        .write_all(b"hello-after-stall")
        .expect("write");
    let app_wire = drain_client_wire(&mut client);
    mode.store(ALLOC_NONE, Ordering::SeqCst);
    let _ = tls.take_event(Event::Data {
        span: Octets::new(app_wire),
    });
    assert!(!tls.holds_event());
    assert!(!tls.has_work());

    // Restore allocator and recover the plaintext cleanly.
    mode.store(ALLOC_NORMAL, Ordering::SeqCst);
    tls.pump();
    let mut got = Vec::new();
    while let Some(Event::Data { span }) = tls.give_event() {
        got.extend_from_slice(span.bytes());
    }
    assert_eq!(got, b"hello-after-stall");
    assert!(!tls.has_work());
}

#[test]
fn allocator_overlong_buffer_does_not_busy_wake() {
    use std::sync::atomic::{AtomicU8, Ordering};

    let (server_cfg, client_cfg) = tls_configs();
    let mode = Arc::new(AtomicU8::new(ALLOC_OVERLONG));
    let mut tls = TlsServer::builder(
        &server_cfg,
        ControlledMake {
            mode: Arc::clone(&mode),
        },
    )
    .build()
    .expect("server");
    let mut client = ClientConnection::new(
        client_cfg,
        ServerName::try_from("example.test").expect("sni"),
    )
    .expect("client");

    let hello = drain_client_wire(&mut client);
    let _ = tls.take_event(Event::Data {
        span: Octets::new(hello),
    });
    assert!(!tls.holds_command());
    assert!(
        !tls.has_work(),
        "must not busy-wake when allocator returns over-long buffer"
    );

    // Stepping with an empty source while allocator still returns over-long buffers stays quiet.
    tls.pump();
    assert!(!tls.has_work());
    assert!(!tls.has_work());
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
    let mut tls = TlsServer::builder(&server_cfg, VecMake)
        .build()
        .expect("server");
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

#[test]
fn a_write_too_long_comes_back_with_its_length_and_the_next_write_goes_out() {
    let (mut tls, mut client) = handshake_done(|server| server.segment_bytes(4).backing_bytes(8));
    let mut write = |bytes: &[u8], len| {
        let span = Octets::new(bytes.to_vec()).part(0, len);
        let refused = tls.take_command(Command::Write { span }).err();
        refused.map(|r| r.why)
    };
    let long = Refusal::Segment { bytes: 5, most: 4 };
    assert_eq!(write(b"12345", 5), Some(long));
    let large = Refusal::Backing { bytes: 9, most: 8 };
    assert_eq!(write(b"123456789", 4), Some(large));
    assert_eq!(write(b"", 0), Some(Refusal::Empty));
    assert_eq!(write(b"1234", 4), None);

    let (_, got) = pump_direct(&mut tls, &mut client);
    assert_eq!(got, b"1234");
    assert!(recv_upper(&mut tls).is_none());
}

#[test]
fn a_write_after_the_end_comes_back_and_the_connection_goes_on() {
    let (mut tls, mut client) = handshake_done(|server| server);
    assert!(send_upper(&mut tls, Command::FinishWrite).is_ok());
    let span = Octets::new(b"late".to_vec());
    let refused = send_upper(&mut tls, Command::Write { span }).err();
    assert_eq!(refused.map(|r| r.why), Some(Refusal::Ended));

    client.writer().write_all(b"still here").expect("write");
    let _ = pump_direct(&mut tls, &mut client);
    assert!(
        matches!(recv_upper(&mut tls), Some(Event::Data { span }) if span.bytes() == b"still here")
    );
}
