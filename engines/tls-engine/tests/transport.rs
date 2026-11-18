use fictionet_core::{Holds, Piece, Source, byte_stream::octets::Octets};
use fictionet_engine_tls::control::{Connection, Output, Progress, RecordAdmission, Side};
use fictionet_engine_tls::tickets::Tickets;
use fictionet_engine_tls::transport::{Effect, ReadState, Session, Transport};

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
