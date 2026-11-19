//! Transport termination, record admission and content delivery.

use fictionet_core::{Holds, Piece, Source, byte_stream::octets::Octets};
use fictionet_engine_tls::control::{
    Connection, FramedRecord, HelloReply, Output, Progress, RecordAdmission, Side,
};
use fictionet_engine_tls::delivery::{ContentStep, Receive, Received};
use fictionet_engine_tls::exporter::Exporters;
use fictionet_engine_tls::handshake::{Epoch, MessageFragment, Receiver};
use fictionet_engine_tls::read::{EarlyReception, OpenedWith, Read, ReadKey, RecordDelivery};
use fictionet_engine_tls::record::{
    Aead, AlertRecord, HEADER, NONCE, Traffic, UsageLimit, WriteKey,
};
use fictionet_engine_tls::tickets::Tickets;
use fictionet_engine_tls::transport::{Effect, ReadState, Session, Transport};
use fictionet_engine_tls::write::{EarlyWrite, RecordIntake, Write};

#[test]
fn unauthenticated_read_end_replaces_pending_output() {
    let mut t = Transport::<_, _, 6>::new([91; 32], 700).unwrap();
    for value in 0..6 {
        assert_eq!(t.emit(value), Ok(()));
    }
    assert_eq!(t.emit(7), Err(7));
    t.transport_end();
    assert_eq!(t.now_ms(), 700);
    assert!(matches!(t.read_state(), ReadState::Failed));
    assert_eq!(t.emit(8), Err(8));
    t.transport_failure();
    assert!(t.holds());
    assert!(matches!(t.next(), Some(Effect::TruncatedEnd)));
    assert!(matches!(t.next(), Some(Effect::Failed(80))));
    assert!(matches!(t.next(), Some(Effect::CloseWrite)));
    t.transport_end();
    assert!(!t.holds());
    assert!(t.next().is_none());
}

#[test]
fn authenticated_read_end_leaves_queued_writes_and_write_failure_is_directional() {
    let mut t = Transport::<_, _, 6>::new([5; 32], 0).unwrap();
    t.emit(93).unwrap();
    t.emit(91).unwrap();
    t.close_read();
    t.transport_end();
    assert!(matches!(t.read_state(), ReadState::Closed(secret) if secret == &[5; 32]));
    assert!(matches!(t.next(), Some(Effect::Protocol(93))));
    t.transport_failure();
    assert!(matches!(t.next(), Some(Effect::Failed(80))));
    assert!(matches!(t.next(), Some(Effect::CloseWrite)));
    assert!(t.next().is_none());
}

#[test]
fn compatibility_ccs_waits_for_queue_room_and_the_local_handshake_window() {
    let mut progress = Progress::new(Side::Server);
    let mut initial = Transport::<_, Output<u8>, 6>::new(
        Session {
            state: Connection {
                progress: Progress::<&[u8]>::new(Side::Server),
                exporters: Exporters::default(),
                state: (),
            },
            tickets: Tickets::<(), 4>::new(),
        },
        0,
    )
    .unwrap();
    assert!(!initial.change_cipher_spec());
    assert!(!initial.holds());

    progress.first_hello = Some(Octets::new(&[1, 0, 0, 0][..]));
    let mut t = Transport::<_, _, 6>::new(
        Session {
            state: Connection {
                progress,
                exporters: Exporters::default(),
                state: (),
            },
            tickets: Tickets::<(), 4>::new(),
        },
        0,
    )
    .unwrap();
    for n in 0..6 {
        assert!(t.emit(Output::Protocol(n)).is_ok());
    }
    t.close_read();
    assert!(!t.output_room(1));
    assert!(!t.change_cipher_spec());
    assert!(matches!(
        t.next(),
        Some(Effect::Protocol(Output::Protocol(0)))
    ));
    assert!(t.output_room(1));
    assert!(t.change_cipher_spec());
    for n in 1..6 {
        assert!(matches!(t.next(), Some(Effect::Protocol(Output::Protocol(i))) if i == n));
    }
    assert!(matches!(
        t.next(),
        Some(Effect::Protocol(Output::ChangeCipherSpec))
    ));
    assert!(!t.holds());
}

type AdmissionEndpoint = Transport<Session<Connection<Vec<u8>, ()>, (), 4>, Output<()>, 6>;

fn admission_endpoint(progress: Progress<Vec<u8>>) -> AdmissionEndpoint {
    Transport::new(
        Session {
            state: Connection {
                progress,
                exporters: Exporters::default(),
                state: (),
            },
            tickets: Tickets::<(), 4>::new(),
        },
        0,
    )
    .unwrap()
}

#[test]
fn records_wait_for_client_finished_without_losing_the_owner() {
    let mut progress = Progress::<Vec<u8>>::new(Side::Client);
    progress.server_finished = true;
    let mut t = admission_endpoint(progress);
    let bytes = vec![23, 3, 3, 0, 1, 7];
    let backing = bytes.as_ptr();
    let RecordAdmission::Blocked(wire) = t.admit_record(Piece::new(bytes)) else {
        panic!("client has yet to send Finished");
    };
    assert_eq!(wire.as_ref().as_ptr(), backing);
    t.close_read();
    assert!(matches!(t.admit_record(wire), RecordAdmission::Ignored));
}

#[test]
fn a_server_reads_nothing_until_it_answers_the_client_hello() {
    let mut progress = Progress::<Vec<u8>>::new(Side::Server);
    progress.hello_reply = HelloReply::Owed;
    let t = admission_endpoint(progress);
    let RecordAdmission::Blocked(wire) = t.admit_record(Piece::new(vec![23, 3, 3, 0, 1, 7])) else {
        panic!("the server owes its EncryptedExtensions");
    };
    let mut progress = Progress::<Vec<u8>>::new(Side::Server);
    progress.hello_reply = HelloReply::Settled;
    let t = admission_endpoint(progress);
    assert!(matches!(t.admit_record(wire), RecordAdmission::Read(_)));
}

#[test]
fn a_closed_write_side_ends_the_wait_for_a_flight() {
    // RFC 8446 section 6.1: closing the write side leaves the read side open.
    let mut client = Progress::<Vec<u8>>::new(Side::Client);
    client.server_finished = true;
    client.write_closed = true;
    let t = admission_endpoint(client);
    let wire = Piece::new(vec![21, 3, 3, 0, 2, 1, 0]);
    let RecordAdmission::Read(wire) = t.admit_record(wire) else {
        panic!("a closed client reads the server's close_notify");
    };
    let mut server = Progress::<Vec<u8>>::new(Side::Server);
    server.hello_reply = HelloReply::Owed;
    server.write_closed = true;
    let t = admission_endpoint(server);
    assert!(matches!(t.admit_record(wire), RecordAdmission::Read(_)));
}

#[test]
fn admitted_records_keep_the_raw_type_and_return_the_decode_alert() {
    let t = Transport::<_, Output<()>, 6>::new(
        Session {
            state: Connection {
                progress: Progress::<Vec<u8>>::new(Side::Server),
                exporters: Exporters::default(),
                state: (),
            },
            tickets: Tickets::<(), 0>::new(),
        },
        0,
    )
    .unwrap();
    let bytes = vec![254, 3, 1, 0, 1, 90];
    let backing = bytes.as_ptr();
    assert!(matches!(t.frame_record(Piece::new(bytes)),
        FramedRecord::Complete { header, wire } if header.kind == 254 && wire.as_ref().as_ptr() == backing));
    assert!(matches!(
        t.frame_record(Piece::new(vec![23, 3, 3, 65, 1])),
        FramedRecord::Malformed {
            description: 22,
            ..
        }
    ));
    assert!(matches!(
        t.frame_record(Piece::new(vec![23, 3, 3, 0, 1])),
        FramedRecord::Malformed {
            description: 50,
            ..
        }
    ));
}

struct NoCipher;

impl Aead for NoCipher {
    fn expansion(&self) -> usize {
        0
    }

    fn seal(&self, _: &[u8; NONCE], _: &mut [u8], _: usize) {}

    fn open(&self, _: &[u8; NONCE], _: &mut [u8], _: usize) -> bool {
        true
    }
}

type Endpoint =
    Transport<Session<Connection<&'static [u8], Write<NoCipher, ()>>, (), 0>, Output<u8>, 6>;

fn endpoint(key: WriteKey<NoCipher>) -> Endpoint {
    endpoint_with_progress(key, Progress::new(Side::Server))
}

fn open_alert<A: Aead, E>(
    peer: &mut Traffic<A>,
    effect: Option<Effect<Output<E>>>,
) -> (u8, Piece<Vec<u8>>) {
    let Some(Effect::Protocol(Output::Alert(AlertRecord::Protected(wire)))) = effect else {
        panic!("the next effect is a protected alert");
    };
    peer.open_owned(Piece::new(wire)).unwrap()
}

fn endpoint_with_progress(key: WriteKey<NoCipher>, progress: Progress<&'static [u8]>) -> Endpoint {
    Transport::new(
        Session {
            state: Connection {
                progress,
                exporters: Exporters::default(),
                state: Write {
                    early: EarlyWrite::Unavailable,
                    key,
                    canceled: false,
                    state: (),
                },
            },
            tickets: Tickets::new(),
        },
        0,
    )
    .unwrap()
}

type HeaderEndpoint = Transport<
    Session<Connection<Vec<u8>, Write<NoCipher, Read<NoCipher, ()>>>, (), 0>,
    Output<u8>,
    6,
>;

fn header_endpoint(key: ReadKey<NoCipher>, early: EarlyReception) -> HeaderEndpoint {
    Transport::new(
        Session {
            state: Connection {
                progress: Progress::new(Side::Server),
                exporters: Exporters::default(),
                state: Write {
                    early: EarlyWrite::Unavailable,
                    key: WriteKey::Plaintext,
                    canceled: false,
                    state: Read {
                        key,
                        early_key: None,
                        early,
                        early_skipped_bytes: 0,
                        early_skip_limit_bytes: 3,
                        state: (),
                    },
                },
            },
            tickets: Tickets::new(),
        },
        0,
    )
    .unwrap()
}

struct KeyTag(u8);

impl Aead for KeyTag {
    fn expansion(&self) -> usize {
        1
    }

    fn seal(&self, _: &[u8; NONCE], wire: &mut [u8], inner: usize) {
        wire[HEADER + inner] = self.0;
        self.mask(wire, inner);
    }

    // Like a stitched AEAD, a failed `open` leaves other bytes in the record.
    fn open(&self, _: &[u8; NONCE], wire: &mut [u8], inner: usize) -> bool {
        if wire[HEADER + inner] != self.0 {
            wire[HEADER..HEADER + inner].fill(0xee);
            return false;
        }
        self.mask(wire, inner);
        true
    }
}

impl KeyTag {
    fn mask(&self, wire: &mut [u8], inner: usize) {
        for byte in &mut wire[HEADER..HEADER + inner] {
            *byte ^= self.0;
        }
    }

    fn record(&self, content: &[u8], kind: u8, padding: usize) -> Vec<u8> {
        let mut wire = vec![0; HEADER + content.len() + 1 + padding + self.expansion()];
        wire[HEADER..HEADER + content.len()].copy_from_slice(content);
        Traffic::new(Self(self.0), [0; NONCE], UsageLimit::SequenceSpace)
            .unwrap()
            .seal(kind, &mut wire, content.len(), padding)
            .unwrap();
        wire
    }
}

type ProtectedEndpoint =
    Transport<Session<Connection<Vec<u8>, Write<KeyTag, Read<KeyTag, ()>>>, (), 0>, Output<u8>, 6>;

fn protected_endpoint(early: EarlyReception, early_key: Option<u8>) -> ProtectedEndpoint {
    let key = |tag| Traffic::new(KeyTag(tag), [0; NONCE], UsageLimit::SequenceSpace).unwrap();
    Transport::new(
        Session {
            state: Connection {
                progress: Progress::new(Side::Server),
                exporters: Exporters::default(),
                state: Write {
                    early: EarlyWrite::Unavailable,
                    key: WriteKey::Plaintext,
                    canceled: false,
                    state: Read {
                        key: ReadKey::Protected {
                            epoch: Epoch::Handshake,
                            traffic: key(81),
                        },
                        early_key: early_key.map(key),
                        early,
                        early_skipped_bytes: 0,
                        early_skip_limit_bytes: 3,
                        state: (),
                    },
                },
            },
            tickets: Tickets::new(),
        },
        0,
    )
    .unwrap()
}

type ContentEndpoint = Transport<
    Session<Connection<Vec<u8>, Write<KeyTag, Read<KeyTag, Receive<()>>>>, (), 0>,
    Output<Received<Vec<u8>>>,
    6,
>;

fn content_endpoint(early: EarlyReception, early_key: Option<u8>, epoch: Epoch) -> ContentEndpoint {
    content_endpoint_with_receiver(early, early_key, epoch, Receiver::new(Vec::new()))
}

fn content_endpoint_with_receiver(
    early: EarlyReception,
    early_key: Option<u8>,
    epoch: Epoch,
    receiver: Receiver,
) -> ContentEndpoint {
    let key = |tag| Traffic::new(KeyTag(tag), [0; NONCE], UsageLimit::SequenceSpace).unwrap();
    let mut progress = Progress::new(Side::Server);
    if matches!(epoch, Epoch::Application(_)) {
        progress.server_finished = true;
        progress.client_finished = true;
    }
    Transport::new(
        Session {
            state: Connection {
                progress,
                exporters: Exporters::default(),
                state: Write {
                    early: EarlyWrite::Unavailable,
                    key: WriteKey::Plaintext,
                    canceled: false,
                    state: Read {
                        key: ReadKey::Protected {
                            epoch,
                            traffic: key(81),
                        },
                        early_key: early_key.map(key),
                        early,
                        early_skipped_bytes: 0,
                        early_skip_limit_bytes: 3,
                        state: Receive {
                            receiver,
                            read_canceled: false,
                            auth_response_pending: false,
                            early_skip_ended: false,
                            early_received_bytes: 0,
                            early_limit_bytes: 3,
                            handshake: (),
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

fn fill_content_queue(tls: &mut ContentEndpoint) {
    for code in 0..6 {
        assert!(tls.emit(Output::Log(code)).is_ok());
    }
}

fn read_sequences(tls: &ContentEndpoint) -> (Option<u64>, Option<u64>) {
    let session = match tls.read_state() {
        ReadState::Open(session) | ReadState::Closed(session) => session,
        ReadState::Failed => panic!("the live traffic was erased"),
    };
    let read = &session.state.state.state;
    let ReadKey::Protected { traffic, .. } = &read.key else {
        panic!("a regular key is installed")
    };
    (
        traffic.next_sequence(),
        read.early_key.as_ref().and_then(Traffic::next_sequence),
    )
}

#[test]
fn application_delivery_retries_on_full_queue_and_commits_once() {
    let mut tls = content_endpoint(EarlyReception::Regular, None, Epoch::Application(false));
    fill_content_queue(&mut tls);
    let mut bytes = vec![0xfa];
    let record = KeyTag(81).record(&[42, 0], 23, 2);
    bytes.extend_from_slice(&record);
    bytes.push(0xfb);
    let mut original = Piece::new(bytes);
    Source::<u8>::skip(&mut original, 1);
    original.truncate(record.len());
    let owner = original.buffer().as_ptr();
    let ContentStep::Blocked(wire) = tls.receive_content(original) else {
        panic!("the application effect requires one slot");
    };
    assert_eq!(wire.as_ref(), record);
    assert_eq!(wire.buffer().as_ptr(), owner);
    assert_eq!(read_sequences(&tls), (Some(0), None));
    assert!(matches!(tls.next(), Some(Effect::Protocol(Output::Log(0)))));
    assert!(matches!(tls.receive_content(wire), ContentStep::Taken));
    assert_eq!(read_sequences(&tls), (Some(1), None));
    for expected in 1..6 {
        assert!(
            matches!(tls.next(), Some(Effect::Protocol(Output::Log(code))) if code == expected)
        );
    }
    let Some(Effect::Protocol(Output::Protocol(Received::Application(payload)))) = tls.next()
    else {
        panic!("exactly one application payload followed the queued effects");
    };
    assert_eq!(payload.start(), 6);
    assert_eq!(payload.as_ref(), &[42, 0]);
    assert_eq!(payload.buffer().as_ptr(), owner);
    assert_eq!(payload.buffer()[0], 0xfa);
    assert_eq!(payload.buffer()[record.len() + 1], 0xfb);
    assert!(tls.next().is_none());
}

#[test]
fn early_application_commits_only_the_early_nonce_and_enforces_its_byte_limit() {
    let mut tls = content_endpoint(EarlyReception::Accepted, Some(42), Epoch::Handshake);
    let wire = Piece::new(KeyTag(42).record(&[5, 6, 7], 23, 1));
    let ContentStep::Taken = tls.receive_content(wire) else {
        panic!("the payload fits the entire configured early-data budget");
    };
    assert_eq!(read_sequences(&tls), (Some(0), Some(1)));
    let ReadState::Open(session) = tls.read_state() else {
        panic!("the connection is still reading");
    };
    assert_eq!(session.state.state.state.state.early_received_bytes, 3);
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Protocol(Received::EarlyApplication(payload))))
            if payload.as_ref() == [5, 6, 7]
    ));

    fill_content_queue(&mut tls);
    let overflow = Piece::new(KeyTag(42).record(&[8], 23, 1));
    assert!(matches!(tls.receive_content(overflow), ContentStep::Taken));
    assert!(matches!(tls.read_state(), ReadState::Failed));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Alert(AlertRecord::Plaintext([
            21, 3, 3, 0, 2, 2, 10
        ]))))
    ));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Log(10)))
    ));
    assert!(matches!(tls.next(), Some(Effect::Failed(10))));
    assert!(matches!(tls.next(), Some(Effect::CloseWrite)));
    assert!(tls.next().is_none());
}

#[test]
fn incomplete_handshake_records_commit_without_output_room() {
    let mut tls = content_endpoint(EarlyReception::Regular, None, Epoch::Handshake);
    fill_content_queue(&mut tls);
    let prefix = Piece::new(KeyTag(81).record(&[11, 0], 22, 1));
    let ContentStep::Taken = tls.receive_content(prefix) else {
        panic!("a prefix needs no output room");
    };
    let body_length = Piece::new(KeyTag(81).record(&[0, 1], 22, 1));
    let ContentStep::Taken = tls.receive_content(body_length) else {
        panic!("the four-byte header still needs a body octet");
    };
    assert_eq!(read_sequences(&tls), (Some(2), None));

    let record = KeyTag(81).record(&[7], 22, 1);
    let ContentStep::Handshake(ready) = tls.receive_content(Piece::new(record)) else {
        panic!("a complete handshake message is held for message processing");
    };
    assert_eq!(ready.payload(), [7]);
    assert_eq!(read_sequences(&tls), (Some(2), None));
    let ReadState::Open(session) = tls.read_state() else {
        panic!("the incomplete message leaves the connection open");
    };
    assert_eq!(
        session.state.state.state.state.receiver.pending(),
        [11, 0, 0, 1]
    );
    for expected in 0..6 {
        assert!(
            matches!(tls.next(), Some(Effect::Protocol(Output::Log(code))) if code == expected)
        );
    }
    assert!(tls.next().is_none());
}

#[test]
fn early_close_waits_for_both_slots_and_commits_the_early_key() {
    let mut tls = content_endpoint(EarlyReception::Accepted, Some(42), Epoch::Handshake);
    fill_content_queue(&mut tls);
    let record = KeyTag(42).record(&[1, 0], 21, 2);
    let mut wire = Piece::new(record.clone());
    for expected in 0..2 {
        let ContentStep::Blocked(original) = tls.receive_content(wire) else {
            panic!("a close notification requires two slots");
        };
        assert_eq!(original.as_ref(), record);
        assert_eq!(read_sequences(&tls), (Some(0), Some(0)));
        assert!(matches!(tls.read_state(), ReadState::Open(_)));
        assert!(
            matches!(tls.next(), Some(Effect::Protocol(Output::Log(code))) if code == expected)
        );
        wire = original;
    }
    assert!(matches!(tls.receive_content(wire), ContentStep::Taken));
    assert!(matches!(tls.read_state(), ReadState::Closed(_)));
    assert_eq!(read_sequences(&tls), (Some(0), Some(1)));
    for expected in 2..6 {
        assert!(
            matches!(tls.next(), Some(Effect::Protocol(Output::Log(code))) if code == expected)
        );
    }
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Protocol(Received::PeerAlert(0))))
    ));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Protocol(Received::CleanEnd)))
    ));
    assert!(tls.next().is_none());
}

#[test]
fn early_fatal_alert_replaces_a_full_queue() {
    let mut tls = content_endpoint(EarlyReception::Accepted, Some(42), Epoch::Handshake);
    fill_content_queue(&mut tls);
    let wire = Piece::new(KeyTag(42).record(&[1, 40], 21, 2));

    assert!(matches!(tls.receive_content(wire), ContentStep::Taken));
    assert!(matches!(tls.read_state(), ReadState::Failed));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Protocol(Received::PeerAlert(40))))
    ));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Log(40)))
    ));
    assert!(matches!(tls.next(), Some(Effect::Failed(40))));
    assert!(matches!(tls.next(), Some(Effect::CloseWrite)));
    assert!(tls.next().is_none());
}

#[test]
fn early_user_canceled_still_reads_a_later_close_notify() {
    let mut tls = content_endpoint(EarlyReception::Accepted, Some(42), Epoch::Handshake);
    let canceled = Piece::new(KeyTag(42).record(&[1, 90], 21, 2));
    let ContentStep::Taken = tls.receive_content(canceled) else {
        panic!("the early key authenticates user_canceled");
    };
    assert_eq!(read_sequences(&tls), (Some(0), Some(1)));
    assert!(matches!(tls.read_state(), ReadState::Open(_)));
    for code in 0..5 {
        assert!(tls.emit(Output::Log(code)).is_ok());
    }
    assert!(!tls.output_room(1));

    let data = Piece::new(KeyTag(42).record(&[5], 23, 1));
    let ContentStep::Taken = tls.receive_content(data) else {
        panic!("early data after user_canceled is still authenticated");
    };
    assert_eq!(read_sequences(&tls), (Some(0), Some(2)));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Protocol(Received::PeerAlert(90))))
    ));
    for expected in 0..5 {
        assert!(
            matches!(tls.next(), Some(Effect::Protocol(Output::Log(code))) if code == expected)
        );
    }
    assert!(tls.next().is_none());

    let closed = Piece::new(KeyTag(42).record(&[1, 0], 21, 2));
    assert!(matches!(tls.receive_content(closed), ContentStep::Taken));
    assert_eq!(read_sequences(&tls), (Some(0), Some(3)));
    assert!(matches!(tls.read_state(), ReadState::Closed(_)));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Protocol(Received::PeerAlert(0))))
    ));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Protocol(Received::CleanEnd)))
    ));
    assert!(tls.next().is_none());
}

#[test]
fn authenticated_all_zero_inner_plaintext_fails_before_canceled_data_delivery() {
    let mut tls = content_endpoint(EarlyReception::Accepted, Some(42), Epoch::Handshake);
    let canceled = Piece::new(KeyTag(42).record(&[1, 90], 21, 0));
    let ContentStep::Taken = tls.receive_content(canceled) else {
        panic!("the early key authenticates user_canceled");
    };
    let mut wire = KeyTag(42).record(&[], 23, 2);
    wire[HEADER] = 42; // Encrypt a zero in place of the inner content type.
    assert!(matches!(
        tls.receive_content(Piece::new(wire)),
        ContentStep::Taken
    ));
    assert_unexpected_message(&mut tls);
}

#[test]
fn data_after_user_canceled_keeps_the_record_layer_rules() {
    let mut tls = content_endpoint(EarlyReception::Accepted, Some(42), Epoch::Handshake);
    let canceled = Piece::new(KeyTag(42).record(&[1, 90], 21, 0));
    assert!(matches!(tls.receive_content(canceled), ContentStep::Taken));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Protocol(Received::PeerAlert(90))))
    ));

    // A handshake record with content is ignored and takes its sequence number.
    let ignored = Piece::new(KeyTag(42).record(&[11, 0], 22, 0));
    assert!(matches!(tls.receive_content(ignored), ContentStep::Taken));
    assert_eq!(read_sequences(&tls), (Some(0), Some(2)));
    assert!(matches!(tls.read_state(), ReadState::Open(_)));
    assert!(tls.next().is_none());

    // An empty handshake record is still an unexpected_message (section 5.4).
    let mut empty = KeyTag(42).record(&[], 23, 0);
    empty[HEADER] = 0x16 ^ 0x2a; // The inner content type Handshake (22), under tag 42.
    let empty = Piece::new(empty);
    assert!(matches!(tls.receive_content(empty), ContentStep::Taken));
    assert_unexpected_message(&mut tls);
}

#[test]
fn an_undefined_content_type_after_user_canceled_fails() {
    let mut tls = content_endpoint(EarlyReception::Accepted, Some(42), Epoch::Handshake);
    let canceled = Piece::new(KeyTag(42).record(&[1, 90], 21, 0));
    assert!(matches!(tls.receive_content(canceled), ContentStep::Taken));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Protocol(Received::PeerAlert(90))))
    ));
    let mut undefined = KeyTag(42).record(&[1], 23, 0);
    undefined[HEADER + 1] = 0x18 ^ 0x2a; // The undefined inner content type 24, under tag 42.
    let undefined = Piece::new(undefined);
    assert!(matches!(tls.receive_content(undefined), ContentStep::Taken));
    assert_unexpected_message(&mut tls);
}

#[test]
fn handshake_continuation_under_a_new_epoch_fails_with_a_full_queue() {
    let mut receiver = Receiver::new(Vec::new());
    assert!(matches!(
        receiver.next_message(&[11, 0], 0, Epoch::Handshake),
        Ok(MessageFragment::Pending)
    ));
    let mut tls = content_endpoint_with_receiver(
        EarlyReception::Regular,
        None,
        Epoch::Application(false),
        receiver,
    );
    fill_content_queue(&mut tls);
    let wire = Piece::new(KeyTag(81).record(&[0, 1], 22, 0));
    assert!(matches!(tls.receive_content(wire), ContentStep::Taken));
    assert_unexpected_message(&mut tls);
}

fn assert_unexpected_message(tls: &mut ContentEndpoint) {
    assert!(matches!(tls.read_state(), ReadState::Failed));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Alert(AlertRecord::Plaintext([
            21, 3, 3, 0, 2, 2, 10
        ]))))
    ));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Log(10)))
    ));
    assert!(matches!(tls.next(), Some(Effect::Failed(10))));
    assert!(matches!(tls.next(), Some(Effect::CloseWrite)));
    assert!(tls.next().is_none());
}

#[test]
fn accepted_early_rejects_handshake_key_alert_with_bad_record_mac() {
    let mut tls = content_endpoint(EarlyReception::Accepted, Some(42), Epoch::Handshake);
    fill_content_queue(&mut tls);
    let alert = Piece::new(KeyTag(81).record(&[1, 0], 21, 1));
    assert!(matches!(tls.receive_content(alert), ContentStep::Taken));
    assert!(matches!(tls.read_state(), ReadState::Failed));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Alert(AlertRecord::Plaintext([
            21, 3, 3, 0, 2, 2, 20
        ]))))
    ));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Log(20)))
    ));
    assert!(matches!(tls.next(), Some(Effect::Failed(20))));
    assert!(matches!(tls.next(), Some(Effect::CloseWrite)));
    assert!(tls.next().is_none());
}

#[test]
fn rejected_early_trials_spend_only_the_budget_for_failed_authentication() {
    let mut tls = protected_endpoint(EarlyReception::TrialAfterServerHello, None);
    for n in 0..6 {
        assert!(tls.emit(Output::Protocol(n)).is_ok());
    }
    let rejected = Piece::new(KeyTag(42).record(&[7], 23, 0));
    assert!(matches!(
        tls.receive_record_for_delivery(rejected),
        RecordDelivery::Taken
    ));
    let handshake = Piece::new(KeyTag(81).record(&[7], 22, 0));
    let RecordDelivery::Ready(ready) = tls.receive_record_for_delivery(handshake) else {
        panic!("the handshake key should open the flight even with full output");
    };
    assert!(matches!(ready.content().opened_with, OpenedWith::Regular));
    assert_eq!(ready.into_content().1.as_ref(), [7]);
    let ReadState::Open(live) = tls.read_state() else {
        panic!("the failed trial exhausted exactly the skip budget");
    };
    assert_eq!(live.state.state.state.early_skipped_bytes, 3);
    let overflow = Piece::new(vec![23, 3, 3, 0, 1, 42]);
    assert!(matches!(
        tls.receive_record_for_delivery(overflow),
        RecordDelivery::Taken
    ));
    assert!(matches!(tls.read_state(), ReadState::Failed));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Alert(AlertRecord::Plaintext([
            21, 3, 3, 0, 2, 2, 10
        ]))))
    ));
}

#[test]
fn a_fatal_alert_follows_the_queued_records_or_waits_for_room() {
    let mut tls = endpoint(WriteKey::Plaintext);
    assert!(tls.emit(Output::ChangeCipherSpec).is_ok());
    assert!(tls.emit(Output::Protocol(5)).is_ok());
    assert!(tls.emit(Output::ChangeCipherSpec).is_ok());
    assert!(tls.emit(Output::ChangeCipherSpec).is_ok());
    // Three records and the alert's four effects do not fit in six slots.
    assert!(!tls.internal_failure());
    assert!(matches!(tls.read_state(), ReadState::Open(_)));
    let malformed = Piece::new(&[23, 3, 3, 0, 1][..]);
    let RecordIntake::Blocked(returned) = tls.receive_envelope(malformed) else {
        panic!("the decode alert must wait for room");
    };
    assert_eq!(returned.as_ref(), [23, 3, 3, 0, 1]);
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::ChangeCipherSpec))
    ));
    assert!(tls.internal_failure());
    assert!(matches!(tls.read_state(), ReadState::Failed));
    // The notification is dropped; the records stay ahead of the alert.
    for _ in 0..2 {
        assert!(matches!(
            tls.next(),
            Some(Effect::Protocol(Output::ChangeCipherSpec))
        ));
    }
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Alert(AlertRecord::Plaintext([
            21, 3, 3, 0, 2, 2, 80
        ]))))
    ));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Log(80)))
    ));
    assert!(matches!(tls.next(), Some(Effect::Failed(80))));
    assert!(matches!(tls.next(), Some(Effect::CloseWrite)));
    assert!(tls.next().is_none());
}

#[test]
fn a_record_that_fails_without_alert_room_is_returned_as_received() {
    let mut tls = content_endpoint(EarlyReception::Regular, None, Epoch::Handshake);
    for _ in 0..3 {
        assert!(tls.emit(Output::ChangeCipherSpec).is_ok());
    }
    // Authenticated under another key: the regular key rejects it.
    let forged = KeyTag(7).record(&[1, 0], 21, 1);
    let ContentStep::Blocked(returned) = tls.receive_content(Piece::new(forged.clone())) else {
        panic!("bad_record_mac must wait for room");
    };
    assert_eq!(returned.as_ref(), forged);
    assert_eq!(read_sequences(&tls), (Some(0), None));
    // Opened, then rejected: no application data before the handshake ends.
    let unexpected = KeyTag(81).record(&[1], 23, 0);
    let ContentStep::Blocked(returned) = tls.receive_content(Piece::new(unexpected.clone())) else {
        panic!("unexpected_message must wait for room");
    };
    assert_eq!(returned.as_ref(), unexpected);
    assert_eq!(read_sequences(&tls), (Some(0), None));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::ChangeCipherSpec))
    ));
    assert!(matches!(tls.receive_content(returned), ContentStep::Taken));
    for _ in 0..2 {
        assert!(matches!(
            tls.next(),
            Some(Effect::Protocol(Output::ChangeCipherSpec))
        ));
    }
    assert_unexpected_message(&mut tls);
}

#[test]
fn a_record_without_output_room_returns_in_its_owner_as_received() {
    let mut tls = content_endpoint(EarlyReception::Accepted, Some(42), Epoch::Handshake);
    fill_content_queue(&mut tls);
    let encrypted = KeyTag(42).record(&[1, 0], 23, 3);
    let mut bytes = vec![0xfa];
    bytes.extend_from_slice(&encrypted);
    bytes.push(0xfb);
    let mut wire = Piece::new(bytes);
    wire.skip(1);
    wire.truncate(encrypted.len());
    let backing = wire.buffer().as_ptr();
    let ContentStep::Blocked(retry) = tls.receive_content(wire) else {
        panic!("early data needs one free slot");
    };
    assert_eq!(retry.as_ref(), encrypted);
    assert_eq!(retry.start(), 1);
    assert_eq!(retry.buffer().as_ptr(), backing);
    assert_eq!(read_sequences(&tls), (Some(0), Some(0)));
    assert!(matches!(tls.next(), Some(Effect::Protocol(Output::Log(0)))));
    assert!(matches!(tls.receive_content(retry), ContentStep::Taken));
    assert_eq!(read_sequences(&tls), (Some(0), Some(1)));
    for code in 1..6 {
        assert!(matches!(tls.next(), Some(Effect::Protocol(Output::Log(found))) if found == code));
    }
    let Some(Effect::Protocol(Output::Protocol(Received::EarlyApplication(payload)))) = tls.next()
    else {
        panic!("the early payload is delivered in its original owner");
    };
    assert_eq!(payload.as_ref(), [1, 0]);
    assert_eq!(payload.buffer().as_ptr(), backing);
    assert_eq!(payload.buffer()[0], 0xfa);
    assert_eq!(payload.buffer()[encrypted.len() + 1], 0xfb);
}

#[test]
fn oversized_cleartext_fails_before_the_content_type_check() {
    let mut tls = header_endpoint(ReadKey::Plaintext, EarlyReception::Regular);
    for n in 0..6 {
        assert!(tls.emit(Output::Protocol(n)).is_ok());
    }
    let mut record = vec![0; 5 + 16_385];
    record[..5].copy_from_slice(&[23, 3, 3, 64, 1]);
    assert!(matches!(
        tls.receive_record_header(Piece::new(record)),
        RecordIntake::Taken
    ));
    assert!(matches!(tls.read_state(), ReadState::Failed));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Alert(AlertRecord::Plaintext([
            21, 3, 3, 0, 2, 2, 22
        ]))))
    ));
}

#[test]
fn rejected_early_data_crosses_the_plaintext_header_checks() {
    let mut tls = header_endpoint(ReadKey::Plaintext, EarlyReception::SkipBeforeServerHello);
    let mut record = vec![0; 5 + 16_640];
    record[..5].copy_from_slice(&[23, 3, 3, 65, 0]);
    let addr = record.as_ptr();
    let outcome = tls.receive_record_header(Piece::new(record));
    assert!(matches!(outcome, RecordIntake::Body { header, wire }
        if header.length == 16_640 && wire.buffer().as_ptr() == addr));
    assert!(tls.next().is_none());
}

#[test]
fn rejected_early_records_spend_ciphertext_budget_even_with_full_output() {
    let mut tls = header_endpoint(ReadKey::Plaintext, EarlyReception::SkipBeforeServerHello);
    for n in 0..6 {
        assert!(tls.emit(Output::Protocol(n)).is_ok());
    }
    for record in [vec![23, 3, 3, 0, 2, 0, 0], vec![23, 3, 3, 0, 1, 0]] {
        assert!(matches!(
            tls.receive_record_before_open(Piece::new(record)),
            RecordIntake::Taken
        ));
    }
    assert!(
        matches!(tls.read_state(), ReadState::Open(s) if s.state.state.state.early_skipped_bytes == 3)
    );
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Protocol(0)))
    ));
    assert!(matches!(
        tls.receive_record_before_open(Piece::new(vec![23, 3, 3, 0, 1, 0])),
        RecordIntake::Taken
    ));
    assert!(matches!(tls.read_state(), ReadState::Failed));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Alert(AlertRecord::Plaintext([
            21, 3, 3, 0, 2, 2, 10
        ]))))
    ));
}

#[test]
fn protected_read_keys_reject_an_unprotected_handshake_record() {
    let key = ReadKey::Protected {
        epoch: Epoch::Handshake,
        traffic: Traffic::new(NoCipher, [0; NONCE], UsageLimit::SequenceSpace).unwrap(),
    };
    let mut tls = header_endpoint(key, EarlyReception::Regular);
    assert!(matches!(
        tls.receive_record_header(Piece::new(vec![22, 3, 3, 0, 1, 1])),
        RecordIntake::Taken
    ));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Alert(AlertRecord::Plaintext([
            21, 3, 3, 0, 2, 2, 10
        ]))))
    ));
}

#[test]
fn incoming_compatibility_ccs_uses_the_peer_window_and_no_queue_room() {
    let mut progress = Progress::new(Side::Server);
    progress.first_hello = Some(Octets::new(&[1, 0, 0, 0][..]));
    progress.server_finished = true;
    let direction = Traffic::new(NoCipher, [0; NONCE], UsageLimit::SequenceSpace).unwrap();
    let mut tls = endpoint_with_progress(WriteKey::Protected(direction), progress);
    for n in 0..6 {
        assert!(tls.emit(Output::Protocol(n)).is_ok());
    }
    assert!(matches!(
        tls.receive_record_prefix(Piece::new(&[20, 3, 1, 0, 1, 1][..])),
        RecordIntake::Taken
    ));
    assert!(matches!(tls.read_state(), ReadState::Open(session)
        if matches!(&session.state.state.key, WriteKey::Protected(key) if key.next_sequence() == Some(0))));
    for n in 0..6 {
        assert!(
            matches!(tls.next(), Some(Effect::Protocol(Output::Protocol(value))) if value == n)
        );
    }
    assert!(!tls.holds());
}

#[test]
fn out_of_window_or_malformed_compatibility_ccs_terminates() {
    for (has_hello, peer_finished, wire) in [
        (false, false, &[20, 3, 3, 0, 1, 1][..]),
        (true, true, &[20, 3, 3, 0, 1, 1][..]),
        (true, false, &[20, 3, 3, 0, 1, 2][..]),
        (true, false, &[20, 3, 3, 0, 2, 1, 1][..]),
    ] {
        let mut progress = Progress::new(Side::Server);
        if has_hello {
            progress.first_hello = Some(Octets::new(&[1, 0, 0, 0][..]));
        }
        progress.client_finished = peer_finished;
        let mut tls = endpoint_with_progress(WriteKey::Plaintext, progress);
        assert!(matches!(
            tls.receive_record_prefix(Piece::new(wire)),
            RecordIntake::Taken
        ));
        assert!(matches!(tls.read_state(), ReadState::Failed));
        assert!(matches!(
            tls.next(),
            Some(Effect::Protocol(Output::Alert(AlertRecord::Plaintext([
                21, 3, 3, 0, 2, 2, 10
            ]))))
        ));
    }
}

#[test]
fn cancel_and_close_preserve_fifo_and_close_only_the_write_half() {
    let mut t = endpoint(WriteKey::Plaintext);
    for n in 0..5 {
        assert!(t.emit(Output::Protocol(n)).is_ok());
    }
    assert!(!t.close());
    assert!(t.cancel());
    assert!(!t.cancel());
    assert!(!t.close());
    for n in 0..5 {
        assert!(matches!(t.next(), Some(Effect::Protocol(Output::Protocol(i))) if i == n));
    }
    assert!(t.close());
    assert!(matches!(
        t.next(),
        Some(Effect::Protocol(Output::Alert(AlertRecord::Plaintext([
            21, 3, 3, 0, 2, 1, 90
        ]))))
    ));
    assert!(matches!(
        t.next(),
        Some(Effect::Protocol(Output::Alert(AlertRecord::Plaintext([
            21, 3, 3, 0, 2, 1, 0
        ]))))
    ));
    assert!(matches!(t.next(), Some(Effect::CloseWrite)));
    assert!(!t.cancel());
    assert!(
        matches!(t.read_state(), ReadState::Open(session) if session.state.progress.write_closed && session.state.state.canceled)
    );
    assert!(t.internal_failure());
    assert!(matches!(t.next(), Some(Effect::Protocol(Output::Log(80)))));
    assert!(matches!(t.next(), Some(Effect::Failed(80))));
    assert!(t.next().is_none());
}

#[test]
fn cancellation_preserves_close_room_and_refuses_without_mutation() {
    for records in [0, 1, 2] {
        let key = Traffic::new(NoCipher, [0; NONCE], UsageLimit::Records(records)).unwrap();
        let mut tls = endpoint(WriteKey::Protected(key));
        for value in 0..6 {
            assert!(tls.emit(Output::Protocol(value)).is_ok());
        }
        assert!(!tls.cancel());
        assert!(matches!(tls.read_state(), ReadState::Open(session)
            if !session.state.progress.write_closed && !session.state.state.canceled
            && matches!(&session.state.state.key, WriteKey::Protected(key) if key.next_sequence() == Some(0))));
        assert!(matches!(
            tls.next(),
            Some(Effect::Protocol(Output::Protocol(0)))
        ));
        assert_eq!(tls.cancel(), records == 2);
        if records < 2 {
            assert!(matches!(tls.read_state(), ReadState::Open(session)
                if !session.state.progress.write_closed && !session.state.state.canceled
                && matches!(&session.state.state.key, WriteKey::Protected(key) if key.next_sequence() == Some(0))));
        }
        for expected in 1..6 {
            assert!(
                matches!(tls.next(), Some(Effect::Protocol(Output::Protocol(value))) if value == expected)
            );
        }
        if records == 0 {
            assert!(!tls.cancel());
            assert!(tls.next().is_none());
            continue;
        }
        if records == 1 {
            assert!(tls.cancel());
        }
        assert!(!tls.cancel());
        assert!(matches!(tls.read_state(), ReadState::Open(session)
            if session.state.progress.write_closed == (records == 1) && session.state.state.canceled
            && matches!(&session.state.state.key, WriteKey::Protected(key) if key.next_sequence() == Some(1))));
        let mut peer = Traffic::new(NoCipher, [0; NONCE], UsageLimit::SequenceSpace).unwrap();
        let description = if records == 1 { 0 } else { 90 };
        let (kind, content) = open_alert(&mut peer, tls.next());
        assert_eq!(kind, 21);
        assert_eq!(content.as_ref(), [1, description]);
        if records == 2 {
            assert!(tls.close());
            let (kind, content) = open_alert(&mut peer, tls.next());
            assert_eq!(kind, 21);
            assert_eq!(content.as_ref(), [1, 0]);
        }
        assert!(matches!(tls.next(), Some(Effect::CloseWrite)));
        assert!(!tls.cancel());
        assert!(!tls.close());
        assert!(tls.next().is_none());
    }
}

#[test]
fn client_alerts_switch_to_the_accepted_early_write_key() {
    for accepted in [false, true] {
        let regular = Traffic::new(KeyTag(81), [0; NONCE], UsageLimit::Records(2)).unwrap();
        let early = Box::new(Traffic::new(KeyTag(42), [0; NONCE], UsageLimit::Records(1)).unwrap());
        let early = if accepted {
            EarlyWrite::Accepted(early)
        } else {
            EarlyWrite::Offered(early)
        };
        let mut tls = Transport::<_, Output<()>, 6>::new(
            Session {
                state: Connection {
                    progress: Progress::<Vec<u8>>::new(Side::Client),
                    exporters: Exporters::default(),
                    state: Write {
                        key: WriteKey::Protected(regular),
                        canceled: false,
                        state: (),
                        early,
                    },
                },
                tickets: Tickets::<(), 0>::new(),
            },
            0,
        )
        .unwrap();
        let selected = if accepted { KeyTag(42) } else { KeyTag(81) };
        let mut peer = Traffic::new(selected, [0; NONCE], UsageLimit::SequenceSpace).unwrap();
        assert!(tls.cancel());
        let (kind, content) = open_alert(&mut peer, tls.next());
        assert_eq!(kind, 21);
        assert_eq!(content.as_ref(), [1, if accepted { 0 } else { 90 }]);
        let ReadState::Open(session) = tls.read_state() else {
            panic!("the warning leaves the read half open");
        };
        let WriteKey::Protected(regular) = &session.state.state.key else {
            panic!("the regular key is retained");
        };
        assert_eq!(regular.next_sequence(), Some(u64::from(!accepted)));
        assert_eq!(session.state.progress.write_closed, accepted);
        assert!(session.state.state.canceled);
        match &session.state.state.early {
            EarlyWrite::Accepted(key) | EarlyWrite::Offered(key) => {
                assert_eq!(key.next_sequence(), Some(u64::from(accepted)));
            }
            EarlyWrite::Unavailable => panic!("the early key is retained"),
        }
        assert!(!tls.cancel());
        assert_eq!(tls.close(), !accepted);
        if accepted {
            assert!(matches!(tls.next(), Some(Effect::CloseWrite)));
            assert!(tls.internal_failure());
            assert!(matches!(
                tls.next(),
                Some(Effect::Protocol(Output::Log(80)))
            ));
            assert!(matches!(tls.next(), Some(Effect::Failed(80))));
            assert!(tls.next().is_none());
        } else {
            let (kind, content) = open_alert(&mut peer, tls.next());
            assert_eq!(kind, 21);
            assert_eq!(content.as_ref(), [1, 0]);
            assert!(matches!(tls.next(), Some(Effect::CloseWrite)));
        }
        assert!(tls.next().is_none());
    }
}

#[test]
fn internal_failure_replaces_a_full_queue_and_uses_the_regular_key() {
    let key = Traffic::new(NoCipher, [0; NONCE], UsageLimit::Records(1)).unwrap();
    let mut t = endpoint(WriteKey::Protected(key));
    for n in 0..6 {
        assert!(t.emit(Output::Protocol(n)).is_ok());
    }
    assert!(t.internal_failure());
    assert!(!t.internal_failure());
    assert!(matches!(t.next(),
        Some(Effect::Protocol(Output::Alert(AlertRecord::Protected(wire)))) if wire == [23, 3, 3, 0, 3, 2, 80, 21]));
    assert!(matches!(t.next(), Some(Effect::Protocol(Output::Log(80)))));
    assert!(matches!(t.next(), Some(Effect::Failed(80))));
    assert!(matches!(t.next(), Some(Effect::CloseWrite)));
    assert!(t.next().is_none());

    let key = Traffic::new(NoCipher, [0; NONCE], UsageLimit::Records(0)).unwrap();
    let mut t = endpoint(WriteKey::Protected(key));
    assert!(t.internal_failure());
    assert!(matches!(t.next(), Some(Effect::Protocol(Output::Log(80)))));
    assert!(matches!(t.next(), Some(Effect::Failed(80))));
    assert!(matches!(t.next(), Some(Effect::CloseWrite)));
    assert!(t.next().is_none());

    let key = Traffic::new(NoCipher, [0; NONCE], UsageLimit::Records(1)).unwrap();
    let mut t = endpoint(WriteKey::Protected(key));
    assert!(t.cancel());
    assert!(!t.close());
    let mut peer = Traffic::new(NoCipher, [0; NONCE], UsageLimit::SequenceSpace).unwrap();
    let (kind, content) = open_alert(&mut peer, t.next());
    assert_eq!(kind, 21);
    assert_eq!(content.as_ref(), [1, 0]);
    assert!(matches!(t.next(), Some(Effect::CloseWrite)));
    assert!(t.internal_failure());
    assert!(matches!(t.next(), Some(Effect::Protocol(Output::Log(80)))));
    assert!(matches!(t.next(), Some(Effect::Failed(80))));
    assert!(t.next().is_none());
}

#[test]
fn malformed_envelopes_replace_a_full_queue_with_the_decode_alert() {
    let short: &'static [u8] = &[23, 3, 3, 0, 1];
    let overflow: &'static [u8] = &[23, 3, 3, 65, 1];
    for (wire, code) in [(short, 50), (overflow, 22)] {
        let mut t = endpoint(WriteKey::Plaintext);
        for value in 0..6 {
            assert!(t.emit(Output::Protocol(value)).is_ok());
        }
        assert!(matches!(
            t.receive_envelope(Piece::new(wire)),
            RecordIntake::Taken
        ));
        assert!(matches!(t.read_state(), ReadState::Failed));
        assert!(matches!(
            t.next(),
            Some(Effect::Protocol(Output::Alert(AlertRecord::Plaintext([
                21, 3, 3, 0, 2, 2, got
            ])))) if got == code
        ));
        assert!(matches!(t.next(), Some(Effect::Protocol(Output::Log(got))) if got == code));
        assert!(matches!(t.next(), Some(Effect::Failed(got)) if got == code));
        assert!(matches!(t.next(), Some(Effect::CloseWrite)));
        assert!(matches!(
            t.receive_envelope(Piece::new(wire)),
            RecordIntake::Taken
        ));
        assert!(t.next().is_none());
    }
}
