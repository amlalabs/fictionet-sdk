//! Private share preparation and entropy consumption.

use fictionet_core::{ChaCha20, Generator, Source, Stream};
use fictionet_engine_tls::control::{Connection, Output, Progress, Side};
use fictionet_engine_tls::delivery::Receive;
use fictionet_engine_tls::exporter::Exporters;
use fictionet_engine_tls::handshake::Receiver;
use fictionet_engine_tls::read::{EarlyReception, Read, ReadKey};
use fictionet_engine_tls::record::WriteKey;
use fictionet_engine_tls::send::SendState;
use fictionet_engine_tls::share::{HelloState, Phase, PrivateShare, Shares};
use fictionet_engine_tls::tickets::Tickets;
use fictionet_engine_tls::transport::{Effect, ReadState, Session, Transport};
use fictionet_engine_tls::write::{EarlyWrite, Write};

#[derive(Debug, PartialEq, Eq)]
struct Key {
    group: u16,
    seed: [u8; 64],
}

struct Derive;

impl PrivateShare<Key> for Derive {
    fn private_key(&self, group: u16, fresh: &[u8; 64]) -> Key {
        Key {
            group,
            seed: *fresh,
        }
    }
}

type Send = Write<(), Read<(), Receive<SendState<HelloState<Stream, Key>>>>>;
type Endpoint = Transport<Session<Connection<Vec<u8>, Send>, (), 0>, Output<()>, 6>;

const SEED: [u8; 32] = [42; 32];

fn endpoint(phase: Phase) -> Endpoint {
    let hello = HelloState {
        phase,
        shares: Shares::new(&[23, 29, 23]),
        entropy: Stream::new(SEED),
    };
    let directions = Write {
        key: WriteKey::Plaintext,
        canceled: false,
        early: EarlyWrite::Unavailable,
        state: Read {
            key: ReadKey::Plaintext,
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
                handshake: SendState {
                    key_update_pending: false,
                    early_sent_bytes: 0,
                    handshake: hello,
                },
            },
        },
    };
    let session = Session {
        state: Connection {
            progress: Progress::new(Side::Client),
            exporters: Exporters::default(),
            state: directions,
        },
        tickets: Tickets::new(),
    };
    Transport::new(session, 0).unwrap()
}

fn shares(tls: &Endpoint) -> &Shares<Key> {
    let ReadState::Open(session) = tls.read_state() else {
        panic!("the test uses an open endpoint");
    };
    &session.state.state.state.state.handshake.handshake.shares
}

#[test]
fn prepare_replaces_one_slot_with_a_fresh_draw_at_full_fifo() {
    let mut tls = endpoint(Phase::Start);
    for code in 0..6 {
        assert!(tls.emit(Output::Log(code)).is_ok());
    }

    assert!(!tls.prepare_share(&Derive, 25));
    assert!(tls.prepare_share(&Derive, 29));
    let first = shares(&tls).get(29).unwrap();
    assert_eq!(first.seed, ChaCha20.block(&SEED, 0));
    let slot = std::ptr::from_ref(first);

    assert!(tls.prepare_share(&Derive, 23));
    assert!(tls.prepare_share(&Derive, 29));
    let replacement = shares(&tls).get(29).unwrap();
    assert_eq!(std::ptr::from_ref(replacement), slot);
    assert_eq!(replacement.seed, ChaCha20.block(&SEED, 2));
    let other = shares(&tls).get(23).unwrap();
    assert_eq!(other.group, 23);
    assert_eq!(other.seed, ChaCha20.block(&SEED, 1));

    for expected in 0..6 {
        assert!(
            matches!(tls.next(), Some(Effect::Protocol(Output::Log(code))) if code == expected)
        );
    }
    assert!(tls.next().is_none());
}

#[test]
fn prepare_refuses_once_hello_negotiation_is_complete() {
    let mut tls = endpoint(Phase::EncryptedExtensions);
    assert!(!tls.prepare_share(&Derive, 29));
    assert!(shares(&tls).get(29).is_none());
    assert!(tls.next().is_none());
}
