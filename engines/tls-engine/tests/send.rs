//! Application record sending and early traffic budgets.

use fictionet_core::{Piece, Source};
use fictionet_engine_tls::control::{Connection, Output, Progress, Side};
use fictionet_engine_tls::delivery::Receive;
use fictionet_engine_tls::exporter::Exporters;
use fictionet_engine_tls::handshake::Receiver;
use fictionet_engine_tls::read::{EarlyReception, Read, ReadKey};
use fictionet_engine_tls::record::{
    Aead, HEADER, NONCE, SendBuffer, Traffic, UsageLimit, WriteKey,
};
use fictionet_engine_tls::send::SendState;
use fictionet_engine_tls::tickets::Tickets;
use fictionet_engine_tls::transport::{Effect, ReadState, Session, Transport};
use fictionet_engine_tls::write::{EarlyWrite, Write};

struct Tag(u8);

impl Aead for Tag {
    fn expansion(&self) -> usize {
        1
    }

    fn seal(&self, nonce: &[u8; NONCE], wire: &mut [u8], inner: usize) {
        wire[HEADER + inner] = self.0 ^ nonce[NONCE - 1];
    }

    fn open(&self, nonce: &[u8; NONCE], wire: &mut [u8], inner: usize) -> bool {
        wire[HEADER + inner] == self.0 ^ nonce[NONCE - 1]
    }
}

type Directions = Write<Tag, Read<Tag, Receive<SendState<()>>>>;
type Endpoint = Transport<Session<Connection<Vec<u8>, Directions>, (), 0>, Output<()>, 6>;

fn key(tag: u8, records: u64) -> Traffic<Tag> {
    Traffic::new(Tag(tag), [0; NONCE], UsageLimit::Records(records)).unwrap()
}

fn endpoint(early: EarlyWrite<Tag>, update_pending: bool, records: u64) -> Endpoint {
    let mut progress = Progress::new(Side::Client);
    progress.client_finished = matches!(early, EarlyWrite::Unavailable);
    Transport::new(
        Session {
            state: Connection {
                progress,
                exporters: Exporters::default(),
                state: Write {
                    key: WriteKey::Protected(key(81, records)),
                    canceled: false,
                    early,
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
                            early_limit_bytes: 3,
                            handshake: SendState {
                                key_update_pending: update_pending,
                                early_sent_bytes: 0,
                                handshake: (),
                            },
                        },
                    },
                },
            },
            tickets: Tickets::new(),
        },
        0,
    )
    .unwrap()
}

fn directions(endpoint: &Endpoint) -> &Directions {
    let ReadState::Open(session) = endpoint.read_state() else {
        panic!("the test connection is live");
    };
    &session.state.state
}

fn regular_sequence(endpoint: &Endpoint) -> Option<u64> {
    let WriteKey::Protected(traffic) = &directions(endpoint).key else {
        panic!("the test installs a protected direction");
    };
    traffic.next_sequence()
}

#[test]
fn application_retains_two_records_for_alerts() {
    for records in [0, 1, 2, 3] {
        let mut tls = endpoint(EarlyWrite::Unavailable, false, records);
        let payload = Piece::new(vec![42]);
        let owner = payload.buffer().as_ptr();
        match tls.application(payload, SendBuffer::new()) {
            Ok(()) => {
                assert_eq!(records, 3);
                assert_eq!(regular_sequence(&tls), Some(1));
                assert!(matches!(
                    tls.next(),
                    Some(Effect::Protocol(Output::Record(_)))
                ));
            }
            Err((payload, _)) => {
                assert!(records < 3);
                assert_eq!(payload.as_ref(), [42]);
                assert_eq!(payload.buffer().as_ptr(), owner);
                assert_eq!(regular_sequence(&tls), Some(0));
            }
        }
        assert!(tls.next().is_none());
    }
}

#[test]
fn application_defers_at_full_fifo_and_reuses_the_same_record_backing() {
    let mut tls = endpoint(EarlyWrite::Unavailable, false, 4);
    for code in 0..6 {
        assert!(tls.emit(Output::Log(code)).is_ok());
    }
    let mut payload = Piece::new(vec![99, 42, 0, 98]);
    payload.skip(1);
    payload.truncate(2);
    let owner = payload.buffer().as_ptr();
    let Err((payload, buffer)) = tls.application(payload, SendBuffer::new()) else {
        panic!("a full FIFO cannot admit an application record");
    };
    assert_eq!(payload.buffer().as_ptr(), owner);
    assert_eq!(payload.as_ref(), [42, 0]);
    assert_eq!(regular_sequence(&tls), Some(0));
    assert!(matches!(tls.next(), Some(Effect::Protocol(Output::Log(0)))));
    assert!(tls.application(payload, buffer).is_ok());
    for expected in 1..6 {
        assert!(
            matches!(tls.next(), Some(Effect::Protocol(Output::Log(code))) if code == expected)
        );
    }
    let Some(Effect::Protocol(Output::Record(sealed))) = tls.next() else {
        panic!("the queue ends with the sealed application record");
    };
    assert_eq!(sealed.wire(), [23, 3, 3, 0, 4, 42, 0, 23, 81]);
    let record_backing = sealed.wire().as_ptr();
    assert_eq!(regular_sequence(&tls), Some(1));
    assert!(
        tls.application(Piece::new(Vec::new()), sealed.recycle())
            .is_ok()
    );
    let Some(Effect::Protocol(Output::Record(sealed))) = tls.next() else {
        panic!("an empty application record is allowed");
    };
    assert_eq!(sealed.wire().as_ptr(), record_backing);
    assert_eq!(sealed.wire(), [23, 3, 3, 0, 2, 23, 80]);
    assert!(
        tls.application(Piece::new(vec![1]), sealed.recycle())
            .is_err()
    );
    assert_eq!(regular_sequence(&tls), Some(2));
    assert!(tls.next().is_none());
}

#[test]
fn early_application_commits_only_the_early_key_and_exact_budget() {
    let mut tls = endpoint(EarlyWrite::Offered(Box::new(key(42, 8))), false, 8);
    let Err((payload, buffer)) = tls.application(Piece::new(vec![5, 6, 7]), SendBuffer::new())
    else {
        panic!("the client has yet to send its Finished");
    };
    assert!(tls.early_application(payload, buffer).is_ok());
    let Some(Effect::Protocol(Output::Record(sealed))) = tls.next() else {
        panic!("the early write queues a sealed record");
    };
    assert_eq!(sealed.wire(), [23, 3, 3, 0, 5, 5, 6, 7, 23, 42]);
    assert!(
        tls.early_application(Piece::new(vec![8]), sealed.recycle())
            .is_err()
    );
    let tx = directions(&tls);
    assert_eq!(tx.state.state.handshake.early_sent_bytes, 3);
    let EarlyWrite::Offered(traffic) = &tx.early else {
        panic!("an early write leaves negotiation pending");
    };
    assert_eq!(traffic.next_sequence(), Some(1));
    assert_eq!(regular_sequence(&tls), Some(0));
    assert!(tls.next().is_none());
}

#[test]
fn owed_key_update_blocks_application_without_consuming_a_nonce() {
    let mut tls = endpoint(EarlyWrite::Unavailable, true, 8);
    assert!(
        tls.application(Piece::new(vec![1]), SendBuffer::new())
            .is_err()
    );
    assert_eq!(regular_sequence(&tls), Some(0));
    assert!(tls.next().is_none());
    let mut early = endpoint(EarlyWrite::Accepted(Box::new(key(42, 8))), true, 8);
    assert!(
        early
            .early_application(Piece::new(vec![1]), SendBuffer::new())
            .is_err()
    );
    assert_eq!(directions(&early).state.state.handshake.early_sent_bytes, 0);
    assert!(early.next().is_none());
}
