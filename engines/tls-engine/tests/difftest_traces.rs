//! Published RFC 8448 records through the public TLS components.

#[path = "../benches/support/aead.rs"]
#[allow(dead_code, reason = "the traces use the ring adapter")]
mod aead;
#[path = "../../../codec/tests/drive/mod.rs"]
mod drive;
#[allow(dead_code, reason = "the traces share the live record observer and codecs")]
mod live_support;

use fictionet_core::{Piece, Source};
use fictionet_crypto::{Hash, Sha256, tls13};
use fictionet_engine_tls::control::Output;
use fictionet_engine_tls::delivery::{ContentStep, Received};
use fictionet_engine_tls::handshake::Epoch;
use fictionet_engine_tls::read::EarlyReception;
use fictionet_engine_tls::transport::{Effect, ReadState};
use fictionet_proto_tls::body::{self, Body};
use fictionet_proto_tls::tls::{KeyShareHelloRetryRequest, KeyShareServerHello, SelectedPsk, ServerHello13};
use live_support::{CLIENT, SERVER, Observer, SUITES, extensions, parse, positioned_traffic, seal};

const TRACES: &str = include_str!("rfc8448_support/traces.txt");

// Read the publication's length-delimited hex fields, tolerating its page breaks.
fn field(text: &str, name: &str) -> Vec<u8> {
    let marker = format!("      {name} (");
    let tail = text.split_once(&marker).unwrap_or_else(|| panic!("missing {name}")).1;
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
    blocks.iter().copied().find(|block| block.starts_with(name) && !block.lines().next().unwrap().contains("same as")).unwrap()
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
    let start = TRACES.find(&format!("{section}.  ")).unwrap();
    let tail = &TRACES[start..];
    let trace = tail.split_once(&format!("{}.  ", section + 1)).map_or(tail, |(part, _)| part);
    let blocks: Vec<_> = trace.split("   {").skip(1).collect();
    let handshake = [secret(&blocks, "c hs traffic"), secret(&blocks, "s hs traffic")];
    let application = [secret(&blocks, "c ap traffic"), secret(&blocks, "s ap traffic")];
    let mut observers = [Observer::new(SUITES[0], CLIENT), Observer::new(SUITES[0], SERVER)];
    let early = if section == 4 {
        field(operation(&blocks, "client}  derive secret \"tls13 c e traffic\":"), "expanded")
    } else {
        Vec::new()
    };
    let mut transcript = Vec::new();
    let mut hashes = vec![digest(&[])];
    let mut hello = Vec::new();
    let mut hello_session = Vec::new();
    let mut finished = [false; 2];
    let mut early_ended = section != 4;
    let mut installed = false;
    let mut seen = Vec::new();
    for block in &blocks {
        let command = block.lines().next().unwrap();
        if !command.contains("  send ") {
            continue;
        }
        let from = if command.starts_with("client}") { CLIENT } else { SERVER };
        let kind = if command.contains("handshake record") { 22 } else if command.contains("application_data record") { 23 } else if command.contains("alert record") { 21 } else { 20 };
        let expected = field(block, "payload");
        let wire = field(block, "complete record");
        let observer = &mut observers[from];
        observer.first_hello = (!hello.is_empty()).then(|| hello.clone());
        observer.finished = finished;
        // A record observer reconstructs the public state at dispatcher boundaries.
        if wire[0] == 23 {
            let (record_secret, sequence) = if from == CLIENT && !early_ended {
                observer.early = EarlyReception::Accepted;
                observer.early_secret = Some(early.clone());
                observer.early_limit = 6;
                (&early, u64::from(kind == 22))
            } else if finished[from] {
                (&application[from], observer.sequence)
            } else {
                (&handshake[from], observer.sequence)
            };
            let mut writer = positioned_traffic(SUITES[0], record_secret, sequence);
            assert_eq!(seal(&mut writer, kind, &expected), wire, "section {section}: {command}");
        }
        if kind == 21 {
            let mut endpoint = observer.endpoint();
            assert!(matches!(endpoint.receive_content(Piece::new(wire)), ContentStep::Taken));
            assert!(matches!(endpoint.next(), Some(Effect::Protocol(Output::Protocol(Received::PeerAlert(0))))));
            assert!(matches!(endpoint.next(), Some(Effect::Protocol(Output::Protocol(Received::CleanEnd)))));
            assert!(endpoint.next().is_none());
            assert!(matches!(endpoint.read_state(), ReadState::Closed(_)));
            continue;
        }
        let event = observer.record(wire);
        if kind == 23 {
            assert_eq!(if early_ended { &event.application } else { &event.early }, &expected);
            continue;
        }
        if kind == 20 {
            assert_eq!(expected, [1]);
            assert!(event.messages.is_empty());
            continue;
        }
        let recovered: Vec<_> = event.messages.iter().flat_map(|message| message.wire.iter().copied()).collect();
        assert_eq!(recovered, expected);
        for message in event.messages {
            let bytes = &message.wire[4..];
            assert!(body::decode(message.wire[0], bytes).is_ok());
            seen.push((from, message.wire[0]));
            match message.body {
                Body::ClientHello(value) => {
                    assert_eq!(value.legacy_version, 0x0303);
                    assert!(value.suites.of(bytes).unwrap().chunks_exact(2).any(|suite| suite == [0x13, 1]));
                    if hello.is_empty() {
                        hello = message.wire.clone();
                        hello_session = value.session.of(bytes).unwrap().to_vec();
                        if section == 4 {
                            binder(&blocks, &hello);
                        }
                    }
                }
                Body::ServerHello(value) => {
                    assert_eq!(value.suite, 0x1301);
                    assert_eq!(value.session.of(bytes).unwrap(), hello_session);
                    let parsed = parse::<ServerHello13>(bytes);
                    let entries = extensions(value.extensions.unwrap(), bytes);
                    let share = &entries.iter().find(|(kind, _)| *kind == 51).unwrap().1;
                    if parsed.is_retry() {
                        assert_eq!(section, 5);
                        assert_eq!(parse::<KeyShareHelloRetryRequest>(share).selected_group, 23);
                        transcript = vec![254, 0, 0, 32];
                        transcript.extend_from_slice(&digest(&hello));
                    } else {
                        assert_eq!(parse::<KeyShareServerHello>(share).server_share.group, if section == 5 { 23 } else { 29 });
                        if section == 4 {
                            let selected = &entries.iter().find(|(kind, _)| *kind == 41).unwrap().1;
                            assert_eq!(parse::<SelectedPsk>(selected).identity, 0);
                        }
                        installed = true;
                    }
                }
                Body::EncryptedExtensions(value) => {
                    let entries = extensions(value, bytes);
                    assert_eq!(entries.iter().find(|(kind, _)| *kind == 42).map(|(_, data)| data.as_slice()), (section == 4).then_some(&[][..]));
                }
                Body::CertificateRequest(value) => {
                    assert_eq!(section, 6);
                    assert_eq!(value.context.of(bytes).unwrap(), []);
                    assert!(extensions(value.extensions, bytes).iter().any(|(kind, _)| *kind == 13));
                }
                Body::Certificate(value) => {
                    assert_eq!(value.context.of(bytes).unwrap(), []);
                    assert!(!value.entries.of(bytes).unwrap().is_empty());
                }
                Body::CertificateVerify(value) => assert!(!value.signature.of(bytes).unwrap().is_empty()),
                Body::EndOfEarlyData => {
                    assert_eq!(bytes, []);
                    assert!(matches!(message.epoch, Epoch::Early));
                    early_ended = true;
                    observer.early = EarlyReception::Regular;
                    observer.early_secret = None;
                    observer.install(handshake[CLIENT].clone(), Epoch::Handshake);
                }
                Body::Finished(value) => {
                    assert_eq!(value.of(bytes).unwrap(), tls13::verify_data::<Sha256>(handshake[from].as_slice().try_into().unwrap(), &digest(&transcript)).unwrap());
                    finished[from] = true;
                    observer.install(application[from].clone(), Epoch::Application(false));
                }
                _ => panic!("unprinted handshake kind"),
            }
            transcript.extend_from_slice(&message.wire);
            hashes.push(digest(&transcript));
        }
        if installed && kind == 22 && expected[0] == 2 {
            for side in [CLIENT, SERVER] {
                observers[side].install(handshake[side].clone(), Epoch::Handshake);
            }
        }
    }
    assert_eq!(finished, [true, true]);
    assert!(seen.contains(&(SERVER, 8)));
    assert_eq!(seen.contains(&(SERVER, 13)), section == 6);
    assert_eq!(seen.contains(&(CLIENT, 5)), section == 4);
    if section == 7 {
        assert_eq!(hello_session.len(), 32);
    }
    // Every printed transcript cutoff must be a hash of reassembled messages.
    for block in &blocks {
        if block.contains("      hash (32 octets):") {
            let expected = field(block, "hash");
            assert!(hashes.iter().any(|hash| hash.as_slice() == expected), "section {section}: {}", block.lines().next().unwrap());
        }
    }
}

fn binder(blocks: &[&str], hello: &[u8]) {
    let calculation = operation(blocks, "client}  calculate PSK binder:");
    let truncated = field(calculation, "ClientHello");
    assert_eq!(&hello[..truncated.len()], truncated);
    let hash = digest(&truncated);
    assert_eq!(hash.as_slice(), field(calculation, "binder hash"));
    let psk = field(operation(blocks, "client}  extract secret \"early\":"), "IKM");
    let key = tls13::Early::<Sha256>::new(Some(&psk)).binder_key(false).unwrap();
    let value = tls13::verify_data::<Sha256>(&key, &hash).unwrap();
    assert_eq!(value.as_slice(), field(calculation, "finished"));
    assert_eq!(&hello[truncated.len()..truncated.len() + 3], &[0, 33, 32]);
    assert_eq!(&hello[truncated.len() + 3..], value);
}
