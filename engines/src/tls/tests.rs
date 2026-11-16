extern crate std;

use super::super::state::{Event, application_allowed, transition};
use super::super::{Command, Input, Network, Output, Tls, put};
use super::*;
use fictionet_core::{FromIter, Piece};
use fictionet_crypto::Aead;
use fictionet_crypto::{Aes128Gcm, EcdsaP256Sha256, P256, Sha256, X25519};
use std::io::{Cursor, Read, Write};

type TestResult<T = ()> = Result<T, &'static str>;
type Hello = Handshake<Bytes, Sha256, X25519, EcdsaP256Sha256, fn(&mut [u8])>;
struct Server {
    record: Tls<Bytes, Aes128Gcm, Sha256>,
    handshake: Hello,
}
impl Server {
    fn state(&self) -> State {
        if self.record.failure.is_some() {
            State::Failed
        } else if self.record.closed {
            State::Closed
        } else {
            self.handshake.state()
        }
    }
    fn controls(&mut self) {
        if !flight_pending(self.handshake.state()) {
            self.record.step(Time(1), &mut self.handshake);
        }
    }
}
impl Server {
    fn step<T, I: Source<T>>(&mut self, now: Time, inputs: &mut I) -> Option<Time>
    where
        Tls<Bytes, Aes128Gcm, Sha256>: SM<T>,
    {
        self.controls();
        let mut did = self.record.step(now, inputs).is_some();
        did |= self.handshake.step(now, &mut self.record).is_some();
        self.controls();
        if did { Some(now) } else { None }
    }
}
impl Server {
    fn network(&mut self) -> Option<Network<Bytes>> {
        self.record.step(Time(1), &mut self.handshake);
        self.handshake.step(Time(1), &mut self.record);
        self.record.step(Time(1), &mut self.handshake);
        let output = Source::<Network<Bytes>>::next(&mut self.record);
        self.record.step(Time(1), &mut self.handshake);
        output
    }
}
impl Server {
    fn application(&mut self) -> Option<Output<Bytes>> {
        Source::<Output<Bytes>>::next(&mut self.record)
    }
}

struct Bytes {
    data: [u8; 16645],
    length: usize,
}

impl Bytes {
    fn empty() -> Self {
        Self {
            data: [0; 16645],
            length: 16645,
        }
    }

    fn from_slice(bytes: &[u8]) -> TestResult<Self> {
        let mut out = Self::empty();
        let mut at = 0;
        put(&mut out.data, &mut at, bytes).map_err(|_| "test buffer capacity")?;
        out.length = at;
        Ok(out)
    }
}

impl AsRef<[u8]> for Bytes {
    fn as_ref(&self) -> &[u8] {
        match self.data.get(..self.length) {
            Some(bytes) => bytes,
            None => &[],
        }
    }
}

impl AsMut<[u8]> for Bytes {
    fn as_mut(&mut self) -> &mut [u8] {
        match self.data.get_mut(..self.length) {
            Some(bytes) => bytes,
            None => &mut [],
        }
    }
}

fn entropy(bytes: &mut [u8]) {
    bytes.fill(7);
}

fn credentials() -> TestResult<(Bytes, <EcdsaP256Sha256 as Sign>::Private)> {
    let (_, public) = P256::offer(&mut entropy);
    let mut der = [0; 138];
    let mut at = 0;
    put(
        &mut der,
        &mut at,
        &[
            0x30, 0x81, 0x87, 2, 1, 0, 0x30, 0x13, 6, 7, 0x2a, 0x86, 0x48, 0xce, 0x3d, 2, 1, 6, 8,
            0x2a, 0x86, 0x48, 0xce, 0x3d, 3, 1, 7, 4, 0x6d, 0x30, 0x6b, 2, 1, 1, 4, 0x20,
        ],
    )
    .map_err(|_| "private key header")?;
    put(&mut der, &mut at, &[7; 32]).map_err(|_| "private scalar")?;
    put(&mut der, &mut at, &[0xa1, 0x44, 3, 0x42, 0]).map_err(|_| "public key header")?;
    put(&mut der, &mut at, public.as_ref()).map_err(|_| "public key")?;
    let encoded = rustls::pki_types::PrivatePkcs8KeyDer::from(der.as_slice());
    let key =
        rcgen::KeyPair::from_pkcs8_der_and_sign_algo(&encoded, &rcgen::PKCS_ECDSA_P256_SHA256)
            .map_err(|_| "certificate key")?;
    let params = rcgen::CertificateParams::new(["localhost".into()])
        .map_err(|_| "certificate parameters")?;
    let certificate = params
        .self_signed(&key)
        .map_err(|_| "certificate signing")?;
    let private = EcdsaP256Sha256::private(&[7; 32]).map_err(|_| "signing key")?;
    Ok((Bytes::from_slice(certificate.der().as_ref())?, private))
}

fn server() -> TestResult<(Server, Bytes)> {
    let (certificate, private) = credentials()?;
    let trust = Bytes::from_slice(certificate.as_ref())?;
    let server = Server {
        record: Tls::new(Bytes::empty()).map_err(|_| "record creation")?,
        handshake: Handshake::server(
            entropy as fn(&mut [u8]),
            private,
            certificate,
            Bytes::empty(),
            None,
        )
        .map_err(|_| "handshake creation")?,
    };
    Ok((server, trust))
}

fn client(trust: &Bytes) -> TestResult<rustls::ClientConnection> {
    let config = client_config(trust)?;
    let name = rustls::pki_types::ServerName::try_from("localhost").map_err(|_| "server name")?;
    rustls::ClientConnection::new(config.into(), name).map_err(|_| "client creation")
}

fn client_config(trust: &Bytes) -> TestResult<rustls::ClientConfig> {
    let mut roots = rustls::RootCertStore::empty();
    roots
        .add(rustls::pki_types::CertificateDer::from(trust.as_ref()))
        .map_err(|_| "trust anchor")?;
    let mut provider = rustls::crypto::ring::default_provider();
    provider
        .cipher_suites
        .retain(|suite| suite.suite() == rustls::CipherSuite::TLS13_AES_128_GCM_SHA256);
    provider
        .kx_groups
        .retain(|group| group.name() == rustls::NamedGroup::X25519);
    let config = rustls::ClientConfig::builder_with_provider(provider.into())
        .with_protocol_versions(&[&rustls::version::TLS13])
        .map_err(|_| "client versions")?
        .with_root_certificates(roots)
        .with_no_client_auth();
    Ok(config)
}

fn supply(server: &mut Server, buffer: Bytes) -> TestResult {
    let mut source = FromIter(core::iter::once(Input::Buffer(buffer)));
    server.step(Time(1), &mut source);
    if matches!(server.state(), State::Failed) {
        return Err("server failed while supplying a buffer");
    }
    Ok(())
}

fn network(server: &mut Server, bytes: &[u8], chunk: usize) -> TestResult {
    for part in bytes.chunks(chunk.max(1)) {
        let mut source = FromIter(core::iter::once(Input::Bytes(Piece::new(
            Bytes::from_slice(part)?,
        ))));
        server.step(Time(1), &mut source);
        if matches!(server.state(), State::Failed) {
            return Err("server rejected network input");
        }
        if source.next().is_some() {
            return Err("test sent input against backpressure");
        }
        let mut draining = server.record.incoming.is_some()
            && server.record.application_length.is_none()
            && !flight_pending(server.state());
        while draining {
            let mut idle = FromIter(core::iter::empty::<Input<Bytes>>());
            if server.step(Time(1), &mut idle).is_none() {
                return Err("held input made no progress");
            }
            draining = server.record.incoming.is_some()
                && server.record.application_length.is_none()
                && !flight_pending(server.state());
        }
    }
    Ok(())
}

fn exchange(
    server: &mut Server,
    client: &mut rustls::ClientConnection,
    chunk: usize,
) -> TestResult {
    let mut pending = Bytes::empty();
    let mut position = 0;
    let mut length = 0;
    let mut running = true;
    let mut steps = 0usize;
    while running {
        running = false;
        steps = steps.saturating_add(1);
        if steps > 100000 {
            return Err("handshake did not make progress");
        }
        if client.wants_write() && position == length {
            let mut writer = Cursor::new(pending.as_mut());
            client
                .write_tls(&mut writer)
                .map_err(|_| "client TLS write")?;
            length = usize::try_from(writer.position()).map_err(|_| "client record length")?;
            position = 0;
            running = true;
        }
        if position < length
            && server.record.application_length.is_none()
            && !flight_pending(server.state())
            && server.record.incoming.is_none()
        {
            let end = position.saturating_add(chunk.max(1)).min(length);
            network(
                server,
                pending
                    .as_ref()
                    .get(position..end)
                    .ok_or("client record bounds")?,
                chunk,
            )?;
            position = end;
            running = true;
        }
        let mut idle = FromIter(core::iter::empty::<Input<Bytes>>());
        running |= server.step(Time(1), &mut idle).is_some();
        match server.network() {
            Some(Network::Bytes { bytes, length }) => {
                let mut reader =
                    Cursor::new(bytes.as_ref().get(..length).ok_or("server record bounds")?);
                client
                    .read_tls(&mut reader)
                    .map_err(|_| "client TLS read")?;
                client
                    .process_new_packets()
                    .map_err(|_| "client rejected server record")?;
                supply(server, bytes)?;
                running = true;
            }
            None => {}
        }
        if let Some(output) = server.application() {
            return match output {
                Output::Application { .. } => Err("application data during handshake"),
                Output::Closed | Output::Failed(_) => Err("server terminated handshake"),
            };
        }
    }
    assert!(!client.is_handshaking());
    assert!(matches!(server.state(), State::Connected));
    Ok(())
}

#[test]
fn trusted_rustls_peer_completes_handshake_for_arbitrary_transport_cuts() -> TestResult {
    for chunk in [1, 2, 3, 4, 5, 31, 257, 16645] {
        let (mut server, trust) = server()?;
        let mut client = client(&trust)?;
        supply(&mut server, Bytes::empty())?;
        exchange(&mut server, &mut client, chunk)?;
    }
    Ok(())
}

#[test]
fn application_data_survives_both_directions_and_key_updates() -> TestResult {
    let (mut server, trust) = server()?;
    let mut client = client(&trust)?;
    supply(&mut server, Bytes::empty())?;
    exchange(&mut server, &mut client, 7)?;
    for update in [false, true, true] {
        if update {
            let mut commands = FromIter(core::iter::once(Command::KeyUpdate));
            server.step(Time(2), &mut commands);
            exchange(&mut server, &mut client, 3)?;
        }
        let input = b"a request whose content must survive encryption";
        client
            .writer()
            .write_all(input)
            .map_err(|_| "application write")?;
        let mut encrypted = Bytes::empty();
        let mut writer = Cursor::new(encrypted.as_mut());
        client
            .write_tls(&mut writer)
            .map_err(|_| "encrypted write")?;
        let used = usize::try_from(writer.position()).map_err(|_| "record length")?;
        network(
            &mut server,
            encrypted.as_ref().get(..used).ok_or("record bounds")?,
            5,
        )?;
        let Some(Output::Application {
            bytes,
            start,
            length,
        }) = server.application()
        else {
            return Err("authenticated application data not delivered");
        };
        let end = start.checked_add(length).ok_or("application bounds")?;
        let received = bytes.as_ref().get(start..end).ok_or("application bounds")?;
        assert!(received.iter().eq(input.iter()));
        let reply = Bytes::from_slice(received)?;
        let mut returned = FromIter(core::iter::once(Command::Buffer(bytes)));
        server.step(Time(3), &mut returned);
        let mut commands = FromIter(core::iter::once(Command::Application(Piece::new(reply))));
        server.step(Time(3), &mut commands);
        let Some(Network::Bytes { bytes, length }) = server.network() else {
            return Err("application response not encrypted");
        };
        client
            .read_tls(&mut Cursor::new(
                bytes.as_ref().get(..length).ok_or("response bounds")?,
            ))
            .map_err(|_| "response read")?;
        client
            .process_new_packets()
            .map_err(|_| "response authentication")?;
        let mut response = [0; 128];
        let length = client
            .reader()
            .read(&mut response)
            .map_err(|_| "response plaintext")?;
        assert!(
            response
                .get(..length)
                .ok_or("response length")?
                .iter()
                .eq(input.iter())
        );
        supply(&mut server, bytes)?;
    }
    Ok(())
}

#[test]
fn every_unverified_or_misaligned_finished_is_rejected() {
    for state in [
        State::Start,
        State::Negotiated,
        State::ServerHello,
        State::EncryptedExtensions,
        State::Certificate,
        State::CertificateVerify,
        State::WaitFinished,
        State::Connected,
        State::Closed,
        State::Failed,
    ] {
        for verified in [false, true] {
            for boundary in [false, true] {
                let next = transition(state, Event::Finished, verified, boundary);
                if matches!(next, State::Connected) {
                    assert!(matches!(state, State::WaitFinished) && verified && boundary);
                }
            }
        }
        if !matches!(state, State::Connected) {
            assert!(!application_allowed(state));
        }
    }
}

#[test]
fn output_and_buffer_backpressure_do_not_consume_input() -> TestResult {
    let (mut server, _) = server()?;
    supply(&mut server, Bytes::empty())?;
    let mut pending = FromIter(core::iter::once(Input::Buffer(Bytes::empty())));
    server.step(Time(1), &mut pending);
    assert!(pending.next().is_none());
    let mut extra = FromIter(core::iter::once(Input::Buffer(Bytes::empty())));
    assert!(server.step(Time(1), &mut extra).is_none());
    assert!(extra.next().is_some());
    let mut bytes = FromIter(core::iter::once(Input::Bytes(Piece::new(
        Bytes::from_slice(b"unread")?,
    ))));
    assert!(server.step(Time(2), &mut bytes).is_none());
    assert!(bytes.next().is_some());
    Ok(())
}

#[test]
fn handshake_state_advances_only_when_the_network_pulls_its_flight() -> TestResult {
    let (mut server, trust) = server()?;
    let mut client = client(&trust)?;
    supply(&mut server, Bytes::empty())?;
    let mut hello = Bytes::empty();
    let mut writer = Cursor::new(hello.as_mut());
    client
        .write_tls(&mut writer)
        .map_err(|_| "ClientHello write")?;
    let used = usize::try_from(writer.position()).map_err(|_| "ClientHello length")?;
    network(
        &mut server,
        hello.as_ref().get(..used).ok_or("ClientHello bytes")?,
        used,
    )?;
    assert!(flight_pending(server.state()));
    let mut idle = FromIter(core::iter::empty::<Input<Bytes>>());
    assert!(server.step(Time(2), &mut idle).is_none());
    assert!(server.application().is_none());
    assert!(matches!(server.state(), State::Negotiated));
    assert!(matches!(server.network(), Some(Network::Bytes { .. })));
    assert!(matches!(server.state(), State::ServerHello));
    assert!(server.network().is_none());
    assert!(server.application().is_none());
    Ok(())
}

#[test]
fn writes_wait_for_storage_and_close_follows_every_accepted_write() -> TestResult {
    let (mut server, trust) = server()?;
    let mut client = client(&trust)?;
    supply(&mut server, Bytes::empty())?;
    exchange(&mut server, &mut client, 7)?;
    let first = b"first application write";
    let second = b"second application write";
    let mut commands = FromIter(core::iter::once(Command::Application(Piece::new(
        Bytes::from_slice(first)?,
    ))));
    server.step(Time(2), &mut commands);
    assert!(commands.next().is_none());
    assert!(server.application().is_none());
    let Some(Network::Bytes { bytes, length }) = server.network() else {
        return Err("first write missing");
    };
    client
        .read_tls(&mut Cursor::new(
            bytes.as_ref().get(..length).ok_or("first record")?,
        ))
        .map_err(|_| "first record read")?;
    client
        .process_new_packets()
        .map_err(|_| "first record authentication")?;
    let mut commands = FromIter(core::iter::once(Command::Application(Piece::new(
        Bytes::from_slice(second)?,
    ))));
    server.step(Time(3), &mut commands);
    assert!(commands.next().is_none());
    let mut close = FromIter(core::iter::once(Command::Close));
    server.step(Time(3), &mut close);
    assert!(close.0.len() > 0);
    assert!(server.network().is_none());
    supply(&mut server, bytes)?;
    let Some(Network::Bytes { bytes, length }) = server.network() else {
        return Err("accepted write lost while waiting for storage");
    };
    client
        .read_tls(&mut Cursor::new(
            bytes.as_ref().get(..length).ok_or("second record")?,
        ))
        .map_err(|_| "second record read")?;
    client
        .process_new_packets()
        .map_err(|_| "second record authentication")?;
    let mut received = [0; 128];
    let used = client
        .reader()
        .read(&mut received)
        .map_err(|_| "ordered plaintext")?;
    assert!(
        received
            .get(..used)
            .ok_or("ordered plaintext bounds")?
            .iter()
            .eq(first.iter().chain(second.iter()))
    );
    server.step(Time(4), &mut close);
    assert!(close.next().is_none());
    assert!(server.application().is_none());
    supply(&mut server, bytes)?;
    let Some(Network::Bytes { bytes, length }) = server.network() else {
        return Err("close alert missing");
    };
    client
        .read_tls(&mut Cursor::new(
            bytes.as_ref().get(..length).ok_or("close record")?,
        ))
        .map_err(|_| "close record read")?;
    let closed = client
        .process_new_packets()
        .map_err(|_| "close authentication")?;
    assert!(closed.peer_has_closed());
    assert!(matches!(server.application(), Some(Output::Closed)));
    supply(&mut server, bytes)?;
    assert!(server.application().is_none());
    assert!(server.network().is_none());
    Ok(())
}

#[test]
fn each_side_keeps_its_data_until_its_neighbor_pulls_and_returns_storage() -> TestResult {
    let (mut server, trust) = server()?;
    let mut client = client(&trust)?;
    supply(&mut server, Bytes::empty())?;
    exchange(&mut server, &mut client, 3)?;
    let content = b"retained application bytes";
    let record = protected(&server, content, 23)?;
    let mut input = FromIter(core::iter::once(Input::Bytes(Piece::new(record))));
    server.step(Time(2), &mut input);
    assert!(server.network().is_none());
    let next = protected(&server, content, 23)?;
    let mut input = FromIter(core::iter::once(Input::Bytes(Piece::new(next))));
    server.step(Time(3), &mut input);
    let mut blocked = FromIter(core::iter::once(Input::Bytes(Piece::new(Bytes::empty()))));
    assert!(server.step(Time(3), &mut blocked).is_none());
    assert!(blocked.next().is_some());
    let Some(Output::Application {
        bytes,
        start,
        length,
    }) = server.application()
    else {
        return Err("unpulled application data lost");
    };
    let end = start.checked_add(length).ok_or("application range")?;
    assert!(
        bytes
            .as_ref()
            .get(start..end)
            .ok_or("application bytes")?
            .iter()
            .eq(content.iter())
    );
    let mut idle = FromIter(core::iter::empty::<Input<Bytes>>());
    assert!(server.step(Time(4), &mut idle).is_none());
    assert!(server.application().is_none());
    let mut returned = FromIter(core::iter::once(Command::Buffer(bytes)));
    server.step(Time(4), &mut returned);
    assert!(returned.next().is_none());
    let Some(Output::Application {
        bytes,
        start,
        length,
    }) = server.application()
    else {
        return Err("returned application storage did not resume input");
    };
    let end = start.checked_add(length).ok_or("application range")?;
    assert!(
        bytes
            .as_ref()
            .get(start..end)
            .ok_or("application bytes")?
            .iter()
            .eq(content.iter())
    );
    assert!(server.application().is_none());
    Ok(())
}

fn before_finished() -> TestResult<Server> {
    let (mut server, trust) = server()?;
    let mut client = client(&trust)?;
    supply(&mut server, Bytes::empty())?;
    let mut hello = Bytes::empty();
    let mut writer = Cursor::new(hello.as_mut());
    client
        .write_tls(&mut writer)
        .map_err(|_| "ClientHello write")?;
    let used = usize::try_from(writer.position()).map_err(|_| "ClientHello length")?;
    network(
        &mut server,
        hello.as_ref().get(..used).ok_or("ClientHello bounds")?,
        used,
    )?;
    let mut running = true;
    while running {
        let mut idle = FromIter(core::iter::empty::<Input<Bytes>>());
        server.step(Time(1), &mut idle);
        match server.network() {
            Some(Network::Bytes { bytes, length }) => {
                client
                    .read_tls(&mut Cursor::new(
                        bytes.as_ref().get(..length).ok_or("flight bounds")?,
                    ))
                    .map_err(|_| "flight read")?;
                client
                    .process_new_packets()
                    .map_err(|_| "flight authentication")?;
                supply(&mut server, bytes)?;
            }
            _ => return Err("server flight stopped"),
        }
        running = flight_pending(server.state());
    }
    assert!(matches!(server.state(), State::WaitFinished));
    Ok(server)
}

fn protected(server: &Server, content: &[u8], kind: u8) -> TestResult<Bytes> {
    let mut buffer = Bytes::empty();
    let mut at = 5;
    put(buffer.as_mut(), &mut at, content).map_err(|_| "protected content")?;
    put(buffer.as_mut(), &mut at, &[kind]).map_err(|_| "protected kind")?;
    let length = at
        .checked_sub(5)
        .and_then(|n| n.checked_add(16))
        .ok_or("protected length")?;
    let [a, b] = u16::try_from(length)
        .map_err(|_| "protected length")?
        .to_be_bytes();
    let header = [23, 3, 3, a, b];
    put(buffer.as_mut(), &mut 0, &header).map_err(|_| "protected header")?;
    let mut tag = [0; 16];
    server
        .record
        .read_key
        .as_ref()
        .ok_or("read key")?
        .seal(
            &tls13::nonce(&server.record.read_iv, server.record.read_sequence),
            &header,
            buffer.as_mut().get_mut(5..at).ok_or("protected bounds")?,
            &mut tag,
        )
        .map_err(|_| "record encryption")?;
    put(buffer.as_mut(), &mut at, &tag).map_err(|_| "protected tag")?;
    buffer.length = at;
    Ok(buffer)
}

fn rejected_without_application(server: &mut Server, record: Bytes) -> TestResult {
    let mut source = FromIter(core::iter::once(Input::Bytes(Piece::new(record))));
    server.step(Time(2), &mut source);
    assert!(matches!(server.state(), State::Failed));
    while let Some(output) = server.application() {
        assert!(!matches!(output, Output::Application { .. }));
        let mut idle = FromIter(core::iter::empty::<Input<Bytes>>());
        server.step(Time(2), &mut idle);
    }
    Ok(())
}

#[test]
fn authenticated_application_data_is_withheld_until_peer_finished() -> TestResult {
    let mut server = before_finished()?;
    let record = protected(&server, b"early application data", 23)?;
    rejected_without_application(&mut server, record)
}

#[test]
fn releasing_early_data_is_detected_by_the_application_gate_property() -> TestResult {
    let mut server = before_finished()?;
    let record = protected(&server, b"early application data", 23)?;
    // The control deliberately bypasses peer authentication.
    server.handshake.state = State::Connected;
    server.record.connected = true;
    let mut source = FromIter(core::iter::once(Input::Bytes(Piece::new(record))));
    server.step(Time(2), &mut source);
    assert!(matches!(
        server.application(),
        Some(Output::Application { .. })
    ));
    Ok(())
}

#[test]
fn incorrect_finished_and_finished_crossing_a_key_boundary_never_connect() -> TestResult {
    for trailing in [false, true] {
        let mut server = before_finished()?;
        let digest = server.handshake.transcript.clone().finish();
        let mut verify = tls13::verify_data::<Sha256>(&server.handshake.client_handshake, &digest)
            .map_err(|_| "Finished calculation")?;
        if !trailing {
            let byte = verify.first_mut().ok_or("Finished data")?;
            *byte ^= 1;
        }
        let mut message = [0; 41];
        let mut at = 0;
        put(&mut message, &mut at, &[20, 0, 0, 32]).map_err(|_| "Finished header")?;
        put(&mut message, &mut at, &verify).map_err(|_| "Finished body")?;
        if trailing {
            put(&mut message, &mut at, &[24, 0, 0, 1, 0]).map_err(|_| "trailing handshake")?;
        }
        let record = protected(&server, message.get(..at).ok_or("Finished bounds")?, 22)?;
        rejected_without_application(&mut server, record)?;
    }
    Ok(())
}

#[test]
fn key_update_with_trailing_bytes_cannot_replace_the_read_key() -> TestResult {
    let (mut server, trust) = server()?;
    let mut client = client(&trust)?;
    supply(&mut server, Bytes::empty())?;
    exchange(&mut server, &mut client, 11)?;
    let before = server.handshake.client_application;
    let record = protected(&server, &[24, 0, 0, 1, 0, 24, 0, 0, 1, 0], 22)?;
    rejected_without_application(&mut server, record)?;
    assert!(before.iter().eq(server.handshake.client_application.iter()));
    Ok(())
}

#[test]
fn invalid_record_tags_and_exhausted_sequences_never_release_application_bytes() -> TestResult {
    for exhausted in [false, true] {
        let (mut server, trust) = server()?;
        let mut client = client(&trust)?;
        supply(&mut server, Bytes::empty())?;
        exchange(&mut server, &mut client, 13)?;
        if exhausted {
            server.record.read_sequence = u64::MAX;
        }
        let mut record = protected(&server, b"authenticated bytes", 23)?;
        if !exhausted {
            let byte = record.as_mut().last_mut().ok_or("tag byte")?;
            *byte ^= 1;
        }
        let sequence = server.record.read_sequence;
        rejected_without_application(&mut server, record)?;
        assert!(server.record.read_sequence >= sequence);
    }
    Ok(())
}

#[test]
fn declining_psk_still_requires_modes_and_the_last_extension_position() -> TestResult {
    let (_, trust) = server()?;
    let mut peer = client(&trust)?;
    let mut original = Bytes::empty();
    let mut writer = Cursor::new(original.as_mut());
    peer.write_tls(&mut writer)
        .map_err(|_| "ClientHello write")?;
    let header = read::<wire::HandshakeHeader>(
        Time(1),
        original.as_ref().get(5..9).ok_or("ClientHello envelope")?,
    )
    .map_err(|_| "ClientHello header")?;
    let end = usize::try_from(header.length)
        .map_err(|_| "ClientHello length")?
        .checked_add(9)
        .ok_or("ClientHello end")?;
    let body = original.as_ref().get(9..end).ok_or("ClientHello body")?;
    let hello = read::<wire::ClientHello13>(Time(1), body).map_err(|_| "ClientHello parse")?;
    let extension_at = hello
        .extensions
        .entries
        .span
        .start
        .checked_sub(2)
        .ok_or("extension vector")?;
    for last in [false, true] {
        for modes in [false, true] {
            let (mut server, _) = server()?;
            let mut message = Bytes::empty();
            let mut at = 4;
            put(
                message.as_mut(),
                &mut at,
                body.get(..extension_at).ok_or("ClientHello prefix")?,
            )
            .map_err(|_| "ClientHello prefix copy")?;
            let length_at = at;
            put(message.as_mut(), &mut at, &[0, 0]).map_err(|_| "extension length space")?;
            let entries_at = at;
            for extension in hello.extensions.entries.items(body) {
                if extension.kind != 45 {
                    let data = extension.data.of(body).ok_or("extension bytes")?;
                    put(message.as_mut(), &mut at, &extension.kind.to_be_bytes())
                        .map_err(|_| "extension kind")?;
                    put(
                        message.as_mut(),
                        &mut at,
                        &u16::try_from(data.len())
                            .map_err(|_| "extension length")?
                            .to_be_bytes(),
                    )
                    .map_err(|_| "extension length")?;
                    put(message.as_mut(), &mut at, data).map_err(|_| "extension body")?;
                }
            }
            if modes {
                put(message.as_mut(), &mut at, &[0, 45, 0, 2, 1, 1]).map_err(|_| "PSK modes")?;
            }
            put(
                message.as_mut(),
                &mut at,
                &[0, 41, 0, 44, 0, 7, 0, 1, 7, 0, 0, 0, 0, 0, 33, 32],
            )
            .map_err(|_| "PSK identity and binder prefix")?;
            put(message.as_mut(), &mut at, &[0; 32]).map_err(|_| "declined PSK binder")?;
            if !last {
                put(message.as_mut(), &mut at, &[0xfa, 0xfa, 0, 0])
                    .map_err(|_| "trailing extension")?;
            }
            let entries_length = at.checked_sub(entries_at).ok_or("entries length")?;
            put(
                message.as_mut(),
                &mut { length_at },
                &u16::try_from(entries_length)
                    .map_err(|_| "entries length")?
                    .to_be_bytes(),
            )
            .map_err(|_| "extension vector length")?;
            let body_length = length24(at.checked_sub(4).ok_or("handshake body length")?)
                .map_err(|_| "handshake length")?;
            put(message.as_mut(), &mut 0, &[1]).map_err(|_| "handshake kind")?;
            put(message.as_mut(), &mut 1, &body_length).map_err(|_| "handshake length")?;
            let result = server.handshake.client_hello(
                Time(1),
                message.as_ref().get(..at).ok_or("handshake message")?,
                true,
            );
            assert!(result.is_ok() == (last && modes));
        }
    }
    Ok(())
}

fn serve_peer(server: &mut Server, stream: &mut std::net::TcpStream) -> TestResult {
    supply(server, Bytes::empty())?;
    let mut responded = false;
    loop {
        let mut idle = FromIter(core::iter::empty::<Input<Bytes>>());
        server.step(Time(1), &mut idle);
        if let Some(Network::Bytes { bytes, length }) = server.network() {
            stream
                .write_all(bytes.as_ref().get(..length).ok_or("peer record bounds")?)
                .map_err(|_| "peer network write")?;
            supply(server, bytes)?;
            if responded && server.state() == State::Connected {
                let mut commands = FromIter(core::iter::once(Command::Close));
                server.step(Time(1), &mut commands);
            }
            continue;
        }
        match server.application() {
            Some(Output::Application { bytes, .. }) => {
                assert!(matches!(server.state(), State::Connected));
                responded = true;
                let mut returned = FromIter(core::iter::once(Command::Buffer(bytes)));
                server.step(Time(1), &mut returned);
                let response = Bytes::from_slice(
                    b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                )?;
                let mut commands =
                    FromIter(core::iter::once(Command::Application(Piece::new(response))));
                server.step(Time(1), &mut commands);
            }
            Some(Output::Closed) => break,
            Some(Output::Failed(_)) => return Err("external peer handshake failed"),
            None => {
                if server.record.incoming.is_none() {
                    let mut buffer = Bytes::empty();
                    let length = stream
                        .read(buffer.as_mut())
                        .map_err(|_| "peer network read")?;
                    if length == 0 {
                        return Err("peer closed before response");
                    }
                    buffer.length = length;
                    let mut input = FromIter(core::iter::once(Input::Bytes(Piece::new(buffer))));
                    server.step(Time(1), &mut input);
                    assert!(input.next().is_none());
                }
            }
        }
    }
    assert!(responded);
    Ok(())
}

#[test]
fn openssl_and_curl_can_request_and_receive_https() -> TestResult {
    for openssl in [true, false] {
        let (mut server, _) = server()?;
        let listener = std::net::TcpListener::bind((std::net::Ipv4Addr::LOCALHOST, 0))
            .map_err(|_| "peer listener")?;
        let port = listener
            .local_addr()
            .map_err(|_| "listener address")?
            .port();
        let mut address = [0; 64];
        let mut writer = Cursor::new(address.as_mut_slice());
        if openssl {
            write!(writer, "127.0.0.1:{port}").map_err(|_| "peer address")?;
        } else {
            write!(writer, "https://localhost:{port}/").map_err(|_| "peer URL")?;
        }
        let used = usize::try_from(writer.position()).map_err(|_| "address length")?;
        let address = core::str::from_utf8(address.get(..used).ok_or("address bounds")?)
            .map_err(|_| "address encoding")?;
        let mut command = if openssl {
            let mut command = std::process::Command::new("openssl");
            command.args([
                "s_client",
                "-quiet",
                "-connect",
                address,
                "-servername",
                "localhost",
                "-tls1_3",
                "-ciphersuites",
                "TLS_AES_128_GCM_SHA256",
                "-groups",
                "X25519",
            ]);
            command
        } else {
            let mut command = std::process::Command::new("curl");
            command.args([
                "--insecure",
                "--silent",
                "--show-error",
                "--noproxy",
                "*",
                "--tlsv1.3",
                "--tls-max",
                "1.3",
                "--tls13-ciphers",
                "TLS_AES_128_GCM_SHA256",
                "--curves",
                "X25519",
                "--max-time",
                "5",
                address,
            ]);
            command
        };
        let mut child = command
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .map_err(|_| "external peer spawn")?;
        if let Some(mut input) = child.stdin.take()
            && openssl
        {
            input
                .write_all(b"GET / HTTP/1.1\r\nHost: localhost\r\n\r\n")
                .map_err(|_| "OpenSSL request")?;
        }
        let (mut stream, _) = listener.accept().map_err(|_| "peer accept")?;
        stream
            .set_read_timeout(Some(std::time::Duration::from_secs(5)))
            .map_err(|_| "peer read deadline")?;
        let served = serve_peer(&mut server, &mut stream);
        drop(stream);
        let output = child.wait_with_output().map_err(|_| "external peer exit")?;
        served?;
        let diagnostic =
            core::str::from_utf8(&output.stderr).map_err(|_| "peer diagnostic encoding")?;
        assert!(
            output.status.success(),
            "external peer failed: {diagnostic}"
        );
    }
    Ok(())
}

fn client_packet(
    keys: &rustls::quic::Keys,
    space: Space,
    number: u32,
    offset: u64,
    crypto: &[u8],
    ack: Option<u64>,
) -> TestResult<alloc::vec::Vec<u8>> {
    use fictionet_codec::{emit::Emit, layout::Layout, parse::Span};
    use fictionet_protocols::quic as q;
    let integer = |value| q::VarInt::new(value).map_err(|_| "QUIC integer");
    let mut bytes = alloc::vec![0;1200];
    let mut at = 0;
    put(
        &mut bytes,
        &mut at,
        &[
            if space == Space::Initial { 0xc3 } else { 0xe3 },
            0,
            0,
            0,
            1,
            8,
        ],
    )
    .map_err(|_| "packet header")?;
    put(
        &mut bytes,
        &mut at,
        &if space == Space::Initial {
            [9; 8]
        } else {
            [2; 8]
        },
    )
    .map_err(|_| "destination")?;
    put(&mut bytes, &mut at, &[8]).map_err(|_| "identifier length")?;
    put(&mut bytes, &mut at, &[1; 8]).map_err(|_| "source")?;
    if space == Space::Initial {
        put(&mut bytes, &mut at, &[0]).map_err(|_| "token")?;
    }
    let pn = at.checked_add(2).ok_or("packet number offset")?;
    let packet_length = 1200usize.checked_sub(pn).ok_or("packet length")?;
    let length = u16::try_from(packet_length).map_err(|_| "packet length")? | 0x4000;
    put(&mut bytes, &mut at, &length.to_be_bytes()).map_err(|_| "packet length")?;
    put(&mut bytes, &mut at, &number.to_be_bytes()).map_err(|_| "packet number")?;
    let header_end = at;
    if !crypto.is_empty() {
        let data = Span {
            start: 0,
            end: crypto.len(),
        };
        let frame = q::Frame::Crypto(q::Crypto {
            offset: integer(offset)?,
            data: q::Octets {
                width: integer(u64::try_from(crypto.len()).map_err(|_| "CRYPTO length")?)?.width,
                data,
            },
        });
        let mut emit = q::Frame::emitter(&frame, crypto).map_err(|_| "CRYPTO frame")?;
        let (used, done) = emit.emit(bytes.get_mut(at..1184).ok_or("CRYPTO storage")?);
        at = at.checked_add(used).ok_or("CRYPTO end")?;
        if !done {
            return Err("CRYPTO does not fit");
        }
    }
    if let Some(largest) = ack {
        let frame = q::Frame::Ack(q::Ack {
            head: q::AckHead {
                largest: integer(largest)?,
                delay: integer(0)?,
                count: integer(0)?,
                first_range: integer(0)?,
            },
            ranges: fictionet_codec::layout::List::new(Span::EMPTY, 0),
        });
        let mut emit = q::Frame::emitter(&frame, &[]).map_err(|_| "ACK frame")?;
        let (_, done) = emit.emit(bytes.get_mut(at..1184).ok_or("ACK storage")?);
        if !done {
            return Err("ACK does not fit");
        }
    }
    let (header, body) = bytes
        .split_at_mut_checked(header_end)
        .ok_or("packet split")?;
    let data_end = body.len().checked_sub(16).ok_or("packet tag")?;
    let tag = keys
        .local
        .packet
        .encrypt_in_place(
            u64::from(number),
            header,
            body.get_mut(..data_end).ok_or("packet payload")?,
        )
        .map_err(|_| "client packet encryption")?;
    body.get_mut(data_end..)
        .ok_or("packet tag")?
        .copy_from_slice(tag.as_ref());
    let sample: [u8; 16] = body
        .get(..16)
        .ok_or("header sample")?
        .try_into()
        .map_err(|_| "header sample")?;
    let (first, rest) = header.split_first_mut().ok_or("header byte")?;
    keys.local
        .header
        .encrypt_in_place(
            &sample,
            first,
            rest.get_mut(pn.checked_sub(1).ok_or("packet number")?..)
                .ok_or("packet number")?,
        )
        .map_err(|_| "client header protection")?;
    Ok(bytes)
}

fn server_crypto(
    keys: &rustls::quic::Keys,
    bytes: &mut [u8],
    space: Space,
) -> TestResult<(u64, usize)> {
    let pn: usize = match space {
        Space::Initial => 26,
        Space::Handshake => 25,
        Space::Application => 9,
    };
    let end = pn.checked_add(4).ok_or("header length")?;
    let sample_end = end.checked_add(16).ok_or("sample length")?;
    let sample: [u8; 16] = bytes
        .get(end..sample_end)
        .ok_or("server sample")?
        .try_into()
        .map_err(|_| "server sample")?;
    let (first, rest) = bytes.split_first_mut().ok_or("server header")?;
    keys.remote
        .header
        .decrypt_in_place(
            &sample,
            first,
            rest.get_mut(
                pn.checked_sub(1).ok_or("server number")?
                    ..end.checked_sub(1).ok_or("server number")?,
            )
            .ok_or("server number")?,
        )
        .map_err(|_| "server header protection")?;
    let number = u64::from(u32::from_be_bytes(
        bytes
            .get(pn..end)
            .ok_or("server number")?
            .try_into()
            .map_err(|_| "server number")?,
    ));
    let (header, body) = bytes
        .split_at_mut_checked(end)
        .ok_or("server packet split")?;
    let plain = keys
        .remote
        .packet
        .decrypt_in_place(number, header, body)
        .map_err(|_| "independent packet authentication")?;
    Ok((number, plain.len()))
}

#[test]
fn rustls_quic_authenticates_the_shared_handshake_and_its_packet_keys() -> TestResult {
    for chunk in [1, 2, 17, 8192] {
        quic_exchange(chunk)?;
    }
    Ok(())
}

fn quic_exchange(chunk: usize) -> TestResult {
    use crate::quic_conn as q;
    use fictionet_codec::{layout::Layout, parse::Fed};
    use fictionet_protocols::quic as wire;
    let (certificate, private) = credentials()?;
    let trust = Bytes::from_slice(certificate.as_ref())?;
    let mut connection = q::Connection::<_, Aes128Gcm, Sha256>::new(
        q::Settings {
            role: q::Role::Server,
            version: wire::VERSION_1,
            local_id: crate::quic_endpoint::Id::new(&[2; 8]).map_err(|_| "local identifier")?,
            peer_id: crate::quic_endpoint::Id::new(&[1; 8]).map_err(|_| "peer identifier")?,
            initial_id: crate::quic_endpoint::Id::new(&[9; 8]).map_err(|_| "initial identifier")?,
            original_id: crate::quic_endpoint::Id::new(&[9; 8])
                .map_err(|_| "original identifier")?,
            retry_id: None,
            send_capacity: 8192,
            sent_capacity: 64,
            closing_period: 100,
        },
        [
            alloc::vec![0;8192],
            alloc::vec![0;8192],
            alloc::vec![0;8192],
        ],
    )
    .map_err(|_| "QUIC connection")?;
    let mut local = alloc::vec![0;128];
    let length = connection
        .parameters(&mut local)
        .map_err(|_| "local parameters")?;
    local.truncate(length);
    let expected_parameters = local.clone();
    let peer_parameters = alloc::vec![15, 8, 1, 1, 1, 1, 1, 1, 1, 1];
    let mut handshake = Handshake::<_, Sha256, X25519, EcdsaP256Sha256, _>::server(
        entropy as fn(&mut [u8]),
        private,
        certificate.as_ref().to_vec(),
        alloc::vec![0;8192],
        Some((local, alloc::vec![0;8192])),
    )
    .map_err(|_| "QUIC handshake")?;
    let name = rustls::pki_types::ServerName::try_from("localhost").map_err(|_| "QUIC name")?;
    let mut client = rustls::quic::ClientConnection::new(
        client_config(&trust)?.into(),
        rustls::quic::Version::V1,
        name,
        peer_parameters.clone(),
    )
    .map_err(|_| "QUIC client")?;
    let initial = rustls::crypto::ring::cipher_suite::TLS13_AES_128_GCM_SHA256
        .tls13()
        .and_then(|suite| suite.quic_suite())
        .ok_or("QUIC suite")?
        .keys(&[9; 8], rustls::Side::Client, rustls::quic::Version::V1);
    let mut handshake_keys = None;
    let mut application_keys = None;
    let mut client_bytes = alloc::vec::Vec::new();
    client.write_hs(&mut client_bytes);
    let hello = client_packet(&initial, Space::Initial, 0, 0, &client_bytes, None)?;
    connection.step(
        Time(1),
        &mut FromIter(core::iter::once(q::Network::Datagram(Piece::new(hello)))),
    );
    connection.step(
        Time(1),
        &mut FromIter(core::iter::once(q::Handshake::Buffer(alloc::vec![0;chunk]))),
    );
    let mut client_numbers = [1u32, 0u32];
    let mut finished_sent = false;
    let mut confirmed = false;
    while !confirmed {
        let mut progress = handshake.step(Time(1), &mut connection).is_some();
        if handshake.transmit.is_none() && flight_pending(handshake.state()) {
            progress |= handshake
                .step(
                    Time(1),
                    &mut FromIter(core::iter::once(super::Input::Buffer(alloc::vec![0;8192]))),
                )
                .is_some();
        }
        progress |= connection.step(Time(1), &mut handshake).is_some();
        assert!(!matches!(
            connection.state(),
            q::State::Closing | q::State::Draining | q::State::Closed
        ));
        connection.step(
            Time(1),
            &mut FromIter(core::iter::once(q::Network::Buffer(alloc::vec![0;1200]))),
        );
        if let Some(mut packet) = Source::<q::Datagram<alloc::vec::Vec<u8>>>::next(&mut connection)
        {
            progress = true;
            let first = *packet.bytes.first().ok_or("packet byte")?;
            let space = if first & 0x80 == 0 {
                Space::Application
            } else if first & 0x30 == 0 {
                Space::Initial
            } else {
                Space::Handshake
            };
            let keys = match space {
                Space::Initial => &initial,
                Space::Handshake => handshake_keys.as_ref().ok_or("handshake keys")?,
                Space::Application => application_keys.as_ref().ok_or("application keys")?,
            };
            let (number, length) = server_crypto(
                keys,
                packet
                    .bytes
                    .get_mut(..packet.length)
                    .ok_or("datagram length")?,
                space,
            )?;
            let header: usize = match space {
                Space::Initial => 30,
                Space::Handshake => 29,
                Space::Application => 13,
            };
            let end = header.checked_add(length).ok_or("payload length")?;
            let mut payload = Piece::new(packet.bytes.get(header..end).ok_or("payload")?);
            while !payload.is_empty() {
                let start = payload.start();
                let mut parser = wire::Frame::parser();
                parser.step(Time(1), &mut payload);
                match parser.next() {
                    Some(Ok(Fed::Last(wire::Frame::Crypto(crypto)))) => {
                        let data = payload.buffer().get(start..).ok_or("frame origin")?;
                        client
                            .read_hs(crypto.data.data.of(data).ok_or("CRYPTO bytes")?)
                            .map_err(|_| "rustls handshake authentication")?;
                    }
                    Some(Ok(Fed::Last(wire::Frame::HandshakeDone(_)))) => confirmed = true,
                    Some(Ok(Fed::Last(_))) => {}
                    _ => return Err("server frame"),
                }
            }
            let mut output = alloc::vec::Vec::new();
            match client.write_hs(&mut output) {
                Some(rustls::quic::KeyChange::Handshake { keys }) => handshake_keys = Some(keys),
                Some(rustls::quic::KeyChange::OneRtt { keys, .. }) => application_keys = Some(keys),
                None => {}
            }
            if space != Space::Application {
                let index = if space == Space::Initial { 0 } else { 1 };
                let pn = client_numbers.get_mut(index).ok_or("client number")?;
                let keys = if space == Space::Initial {
                    &initial
                } else {
                    handshake_keys.as_ref().ok_or("handshake keys")?
                };
                let bytes = client_packet(keys, space, *pn, 0, &output, Some(number))?;
                *pn = pn.checked_add(1).ok_or("client number exhausted")?;
                finished_sent |= !output.is_empty();
                connection.step(
                    Time(1),
                    &mut FromIter(core::iter::once(q::Network::Datagram(Piece::new(bytes)))),
                );
            }
        }
        if !progress {
            return Err("QUIC handshake stopped making progress");
        }
    }
    assert!(finished_sent && confirmed && !client.is_handshaking());
    assert!(matches!(handshake.state(), State::Connected));
    assert!(matches!(connection.state(), q::State::Confirmed));
    assert!(
        client
            .quic_transport_parameters()
            .is_some_and(|parameters| parameters == expected_parameters)
    );
    assert!(
        connection
            .peer_parameters()
            .is_some_and(|parameters| parameters == peer_parameters)
    );
    handshake.step(
        Time(1),
        &mut FromIter(core::iter::once(super::Input::KeyUpdate)),
    );
    assert!(matches!(handshake.state(), State::Failed));
    assert!(matches!(
        Source::<super::Output<_, Sha256>>::next(&mut handshake),
        Some(super::Output::Alert(Error::UnexpectedMessage))
    ));
    Ok(())
}

#[test]
fn quic_requires_transport_parameters_before_releasing_handshake_secrets() -> TestResult {
    let (certificate, private) = credentials()?;
    let mut peer = client(&certificate)?;
    let mut bytes = Bytes::empty();
    let mut cursor = Cursor::new(bytes.as_mut());
    peer.write_tls(&mut cursor).map_err(|_| "ClientHello")?;
    let used = usize::try_from(cursor.position()).map_err(|_| "ClientHello length")?;
    let raw = bytes.as_ref().get(5..used).ok_or("ClientHello body")?;
    let length = raw.len();
    let mut handshake = Hello::server(
        entropy,
        private,
        certificate,
        Bytes::empty(),
        Some((Bytes::from_slice(&[])?, Bytes::empty())),
    )
    .map_err(|_| "QUIC handshake")?;
    handshake.step(
        Time(1),
        &mut FromIter(core::iter::once(super::Input::Crypto {
            space: Space::Initial,
            offset: 0,
            bytes: Bytes::from_slice(raw)?,
            start: 0,
            length,
            boundary: false,
        })),
    );
    assert!(matches!(handshake.state(), State::Failed));
    assert!(matches!(
        Source::<super::Output<Bytes, Sha256>>::next(&mut handshake),
        Some(super::Output::Alert(Error::MissingExtension))
    ));
    assert!(Source::<super::Output<Bytes, Sha256>>::next(&mut handshake).is_none());
    Ok(())
}
