use fictionet_core::{Holds, Piece, Source, byte_stream::octets::Octets};
use fictionet_engine_tls::control::{
    Connection, FramedRecord, Output, Progress, RecordAdmission, Side,
};
use fictionet_engine_tls::record::{Aead, AlertRecord, NONCE, Traffic, UsageLimit, WriteKey};
use fictionet_engine_tls::tickets::Tickets;
use fictionet_engine_tls::transport::{Effect, ReadState, Session, Transport};
use fictionet_engine_tls::write::{RecordIntake, Write};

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
                exporters: Default::default(),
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
                exporters: Default::default(),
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

#[test]
fn records_wait_for_client_finished_without_losing_the_owner() {
    let mut progress = Progress::<Vec<u8>>::new(Side::Client);
    progress.server_finished = true;
    let mut t = Transport::<_, Output<()>, 6>::new(
        Session {
            state: Connection {
                progress,
                exporters: Default::default(),
                state: (),
            },
            tickets: Tickets::<(), 4>::new(),
        },
        0,
    )
    .unwrap();
    let bytes = vec![23, 3, 3, 0, 1, 7];
    let backing = bytes.as_ptr();
    let wire = match t.admit_record(Piece::new(bytes)) {
        RecordAdmission::Blocked(wire) => wire,
        _ => panic!("client has yet to send Finished"),
    };
    assert_eq!(wire.as_ref().as_ptr(), backing);
    t.close_read();
    assert!(matches!(t.admit_record(wire), RecordAdmission::Ignored));
}

#[test]
fn admitted_records_keep_the_raw_type_and_return_the_decode_alert() {
    let t = Transport::<_, Output<()>, 6>::new(
        Session {
            state: Connection {
                progress: Progress::<Vec<u8>>::new(Side::Server),
                exporters: Default::default(),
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
        FramedRecord::Malformed(22)
    ));
    assert!(matches!(
        t.frame_record(Piece::new(vec![23, 3, 3, 0, 1])),
        FramedRecord::Malformed(50)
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

fn endpoint_with_progress(key: WriteKey<NoCipher>, progress: Progress<&'static [u8]>) -> Endpoint {
    Transport::new(
        Session {
            state: Connection {
                progress,
                exporters: Default::default(),
                state: Write {
                    key,
                    canceled: false,
                    fragment: vec![1, 2],
                    state: (),
                },
            },
            tickets: Tickets::new(),
        },
        0,
    )
    .unwrap()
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
        matches!(t.read_state(), ReadState::Open(session) if session.state.progress.write_closed && session.state.state.canceled && session.state.state.fragment.is_empty())
    );
    assert!(t.internal_failure());
    assert!(matches!(t.next(), Some(Effect::Protocol(Output::Log(80)))));
    assert!(matches!(t.next(), Some(Effect::Failed(80))));
    assert!(t.next().is_none());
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

    let key = Traffic::new(NoCipher, [0; NONCE], UsageLimit::Records(1)).unwrap();
    let mut t = endpoint(WriteKey::Protected(key));
    assert!(t.cancel());
    assert!(!t.close());
    assert!(t.internal_failure());
    assert!(matches!(t.next(), Some(Effect::Protocol(Output::Log(80)))));
    assert!(matches!(t.next(), Some(Effect::Failed(80))));
    assert!(matches!(t.next(), Some(Effect::CloseWrite)));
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
