//! Published RFC 8448 records through the public TLS components.

#[path = "../benches/support/aead.rs"]
#[allow(dead_code, reason = "the traces use the ring adapter")]
mod aead;
#[path = "../../../codec/tests/drive/mod.rs"]
mod drive;
#[allow(
    dead_code,
    reason = "the traces share the live record observer and codecs"
)]
mod live_support;

use fictionet_core::{Piece, Source};
use fictionet_crypto::{Hash, Sha256, tls13};
use fictionet_engine_tls::control::Output;
use fictionet_engine_tls::delivery::{ContentStep, Received};
use fictionet_engine_tls::handshake::Epoch;
use fictionet_engine_tls::read::EarlyReception;
use fictionet_engine_tls::transport::{Effect, ReadState};
use fictionet_proto_tls::body::{self, Body, ClientHello, ServerHello};
use fictionet_proto_tls::tls::{KeyShare, RetryKeyShare, SelectedPsk, ServerHello13};
use live_support::{
    CLIENT, Message, Observer, SERVER, SUITES, extensions, parse, positioned_traffic, seal,
};

const TRACES: &str = include_str!("rfc8448_support/traces.txt");

// Read the publication's length-delimited hex fields, tolerating its page breaks.
fn field(text: &str, name: &str) -> Vec<u8> {
    let marker = format!("      {name} (");
    let tail = text
        .split_once(&marker)
        .unwrap_or_else(|| panic!("missing {name}"))
        .1;
    let (length, tail) = tail.split_once(" octets):").unwrap();
    let length: usize = length.parse().unwrap();
    let mut bytes = Vec::new();
    for line in tail.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with("Thomson") || line.starts_with("RFC 8448") {
            continue;
        }
        if line == "(empty)" {
            assert_eq!(length, 0);
            return bytes;
        }
        for token in line.split_whitespace() {
            assert_eq!(token.len(), 2, "invalid hex field {name}: {line}");
            bytes.push(u8::from_str_radix(token, 16).unwrap());
        }
        if bytes.len() == length {
            return bytes;
        }
        assert!(bytes.len() < length, "overlong {name}");
    }
    panic!("truncated {name}")
}

fn digest(bytes: &[u8]) -> [u8; 32] {
    let mut hash = Sha256::new();
    hash.update(bytes);
    hash.finish()
}

fn operation<'a>(blocks: &'a [&str], name: &str) -> &'a str {
    blocks
        .iter()
        .copied()
        .find(|block| block.starts_with(name) && !block.lines().next().unwrap().contains("same as"))
        .unwrap()
}

fn secret(blocks: &[&str], label: &str) -> Vec<u8> {
    let name = format!("server}}  derive secret \"tls13 {label}\":");
    field(operation(blocks, &name), "expanded")
}

#[test]
fn resumed_early_records_binder_and_finished() {
    replay(4);
}

#[test]
fn retry_records_and_synthetic_message_hash() {
    replay(5);
}

#[test]
fn mutual_authentication_records_and_finished() {
    replay(6);
}

#[test]
fn compatibility_records_and_echoed_session() {
    replay(7);
}

fn replay(section: u8) {
    let mut replay = Replay::new(section);
    for block in replay.blocks.clone() {
        replay.send(block);
    }
    replay.finish();
}

/// One published trace, with the public state its record observers rebuild.
struct Replay {
    section: u8,
    blocks: Vec<&'static str>,
    handshake: [Vec<u8>; 2],
    application: [Vec<u8>; 2],
    early: Vec<u8>,
    observers: [Observer; 2],
    transcript: Vec<u8>,
    hashes: Vec<[u8; 32]>,
    hello: Vec<u8>,
    hello_session: Vec<u8>,
    finished: [bool; 2],
    early_ended: bool,
    installed: bool,
    seen: Vec<(usize, u8)>,
}

impl Replay {
    fn new(section: u8) -> Self {
        let start = TRACES.find(&format!("{section}.  ")).unwrap();
        let tail = &TRACES[start..];
        let trace = tail
            .split_once(&format!("{}.  ", section + 1))
            .map_or(tail, |(part, _)| part);
        let blocks: Vec<_> = trace.split("   {").skip(1).collect();
        let early = if section == 4 {
            field(
                operation(&blocks, "client}  derive secret \"tls13 c e traffic\":"),
                "expanded",
            )
        } else {
            Vec::new()
        };
        Self {
            section,
            handshake: [
                secret(&blocks, "c hs traffic"),
                secret(&blocks, "s hs traffic"),
            ],
            application: [
                secret(&blocks, "c ap traffic"),
                secret(&blocks, "s ap traffic"),
            ],
            early,
            blocks,
            observers: [
                Observer::new(SUITES[0], CLIENT),
                Observer::new(SUITES[0], SERVER),
            ],
            transcript: Vec::new(),
            hashes: vec![digest(&[])],
            hello: Vec::new(),
            hello_session: Vec::new(),
            finished: [false; 2],
            early_ended: section != 4,
            installed: false,
            seen: Vec::new(),
        }
    }

    // Replay one printed step. Only the records a peer sends reach an observer.
    fn send(&mut self, block: &str) {
        let command = block.lines().next().unwrap();
        if !command.contains("  send ") {
            return;
        }
        let from = if command.starts_with("client}") {
            CLIENT
        } else {
            SERVER
        };
        let kind = if command.contains("handshake record") {
            22
        } else if command.contains("application_data record") {
            23
        } else if command.contains("alert record") {
            21
        } else {
            20
        };
        let expected = field(block, "payload");
        let wire = field(block, "complete record");
        // A record observer reconstructs the public state at dispatcher boundaries.
        self.observers[from].first_hello = (!self.hello.is_empty()).then(|| self.hello.clone());
        self.observers[from].finished = self.finished;
        if wire[0] == 23 {
            self.check_protection(from, kind, &expected, &wire, command);
        }
        if kind == 21 {
            close(&self.observers[from], wire);
            return;
        }
        let event = self.observers[from].record(wire);
        if kind == 23 {
            let delivered = if self.early_ended {
                &event.application
            } else {
                &event.early
            };
            assert_eq!(delivered, &expected);
            return;
        }
        if kind == 20 {
            assert_eq!(expected, [1]);
            assert!(event.messages.is_empty());
            return;
        }
        let recovered: Vec<_> = event
            .messages
            .iter()
            .flat_map(|message| message.wire.iter().copied())
            .collect();
        assert_eq!(recovered, expected);
        for message in event.messages {
            self.message(from, &message);
        }
        if self.installed && expected[0] == 2 {
            for side in [CLIENT, SERVER] {
                self.observers[side].install(self.handshake[side].clone(), Epoch::Handshake);
            }
        }
    }

    // The printed record is the payload sealed under the key the trace derived.
    fn check_protection(
        &mut self,
        from: usize,
        kind: u8,
        payload: &[u8],
        wire: &[u8],
        command: &str,
    ) {
        let observer = &mut self.observers[from];
        let (record_secret, sequence) = if from == CLIENT && !self.early_ended {
            observer.early = EarlyReception::Accepted;
            observer.early_secret = Some(self.early.clone());
            observer.early_limit = 6;
            (&self.early, u64::from(kind == 22))
        } else if self.finished[from] {
            (&self.application[from], observer.sequence)
        } else {
            (&self.handshake[from], observer.sequence)
        };
        let mut writer = positioned_traffic(SUITES[0], record_secret, sequence);
        assert_eq!(
            seal(&mut writer, kind, payload),
            wire,
            "section {}: {command}",
            self.section
        );
    }

    fn message(&mut self, from: usize, message: &Message) {
        let bytes = &message.wire[4..];
        assert!(body::decode(message.wire[0], bytes).is_ok());
        self.seen.push((from, message.wire[0]));
        match message.body {
            Body::ClientHello(value) => self.client_hello(&value, message),
            Body::ServerHello(value) => self.server_hello(&value, bytes),
            Body::EncryptedExtensions(value) => {
                let entries = extensions(value, bytes);
                assert_eq!(
                    entries
                        .iter()
                        .find(|(kind, _)| *kind == 42)
                        .map(|(_, data)| data.as_slice()),
                    (self.section == 4).then_some(&[][..])
                );
            }
            Body::CertificateRequest(value) => {
                assert_eq!(self.section, 6);
                assert_eq!(value.context.of(bytes).unwrap(), []);
                assert!(
                    extensions(value.extensions, bytes)
                        .iter()
                        .any(|(kind, _)| *kind == 13)
                );
            }
            Body::Certificate(value) => {
                assert_eq!(value.context.of(bytes).unwrap(), []);
                assert_ne!(value.entries.of(bytes).unwrap(), []);
            }
            Body::CertificateVerify(value) => {
                assert_ne!(value.signature.of(bytes).unwrap(), []);
            }
            Body::EndOfEarlyData => {
                assert_eq!(bytes, []);
                assert!(matches!(message.epoch, Epoch::Early));
                self.early_ended = true;
                let observer = &mut self.observers[from];
                observer.early = EarlyReception::Regular;
                observer.early_secret = None;
                observer.install(self.handshake[CLIENT].clone(), Epoch::Handshake);
            }
            Body::Finished(value) => {
                assert_eq!(
                    value.of(bytes).unwrap(),
                    tls13::verify_data::<Sha256>(
                        self.handshake[from].as_slice().try_into().unwrap(),
                        &digest(&self.transcript)
                    )
                    .unwrap()
                );
                self.finished[from] = true;
                self.observers[from]
                    .install(self.application[from].clone(), Epoch::Application(false));
            }
            _ => panic!("unprinted handshake kind"),
        }
        self.transcript.extend_from_slice(&message.wire);
        self.hashes.push(digest(&self.transcript));
    }

    fn client_hello(&mut self, value: &ClientHello, message: &Message) {
        let bytes = &message.wire[4..];
        assert_eq!(value.legacy_version, 0x0303);
        let (suites, _) = value.suites.of(bytes).unwrap().as_chunks::<2>();
        assert!(suites.contains(&[0x13, 1]));
        if self.hello.is_empty() {
            self.hello.clone_from(&message.wire);
            self.hello_session = value.session.of(bytes).unwrap().to_vec();
            if self.section == 4 {
                binder(&self.blocks, &self.hello);
            }
        }
    }

    fn server_hello(&mut self, value: &ServerHello, bytes: &[u8]) {
        assert_eq!(value.suite, 0x1301);
        assert_eq!(value.session.of(bytes).unwrap(), self.hello_session);
        let parsed = parse::<ServerHello13>(bytes);
        let entries = extensions(value.extensions.unwrap(), bytes);
        let share = &entries.iter().find(|(kind, _)| *kind == 51).unwrap().1;
        if parsed.is_retry() {
            assert_eq!(self.section, 5);
            assert_eq!(parse::<RetryKeyShare>(share).selected_group, 23);
            self.transcript = vec![254, 0, 0, 32];
            self.transcript.extend_from_slice(&digest(&self.hello));
            return;
        }
        assert_eq!(
            parse::<KeyShare>(share).group,
            if self.section == 5 { 23 } else { 29 }
        );
        if self.section == 4 {
            let selected = &entries.iter().find(|(kind, _)| *kind == 41).unwrap().1;
            assert_eq!(parse::<SelectedPsk>(selected).identity, 0);
        }
        self.installed = true;
    }

    fn finish(self) {
        assert_eq!(self.finished, [true, true]);
        assert!(self.seen.contains(&(SERVER, 8)));
        assert_eq!(self.seen.contains(&(SERVER, 13)), self.section == 6);
        assert_eq!(self.seen.contains(&(CLIENT, 5)), self.section == 4);
        if self.section == 7 {
            assert_eq!(self.hello_session.len(), 32);
        }
        // Every printed transcript cutoff must be a hash of reassembled messages.
        for block in &self.blocks {
            if block.contains("      hash (32 octets):") {
                let expected = field(block, "hash");
                assert!(
                    self.hashes.iter().any(|hash| hash.as_slice() == expected),
                    "section {}: {}",
                    self.section,
                    block.lines().next().unwrap()
                );
            }
        }
    }
}

// A printed alert record is the peer's close_notify: it ends the read side cleanly.
fn close(observer: &Observer, wire: Vec<u8>) {
    let mut endpoint = observer.endpoint();
    assert!(matches!(
        endpoint.receive_content(Piece::new(wire)),
        ContentStep::Taken
    ));
    assert!(matches!(
        endpoint.next(),
        Some(Effect::Protocol(Output::Protocol(Received::PeerAlert(0))))
    ));
    assert!(matches!(
        endpoint.next(),
        Some(Effect::Protocol(Output::Protocol(Received::CleanEnd)))
    ));
    assert!(endpoint.next().is_none());
    assert!(matches!(endpoint.read_state(), ReadState::Closed(_)));
}

fn binder(blocks: &[&str], hello: &[u8]) {
    let calculation = operation(blocks, "client}  calculate PSK binder:");
    let truncated = field(calculation, "ClientHello prefix");
    assert_eq!(&hello[..truncated.len()], truncated);
    let hash = digest(&truncated);
    assert_eq!(hash.as_slice(), field(calculation, "binder hash"));
    let psk = field(
        operation(blocks, "client}  extract secret \"early\":"),
        "IKM",
    );
    let key = tls13::Early::<Sha256>::new(Some(&psk))
        .binder_key(false)
        .unwrap();
    let value = tls13::verify_data::<Sha256>(&key, &hash).unwrap();
    assert_eq!(value.as_slice(), field(calculation, "finished"));
    assert_eq!(&hello[truncated.len()..truncated.len() + 3], &[0, 33, 32]);
    assert_eq!(&hello[truncated.len() + 3..], value);
}
