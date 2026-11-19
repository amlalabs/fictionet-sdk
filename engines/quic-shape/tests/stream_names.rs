use fictionet_core::{Holds, Source};
use fictionet_engine_quic_shape::stream::control::{
    Config, Control, Parameters, Receive, SendLimits,
};
use fictionet_engine_quic_shape::stream::{
    Direction, Frame, Input, LocalOpen, Names, PeerAdmission,
};

#[test]
fn peer_admission_reports_implicit_opens_in_order() {
    let mut names = Names::new(4).unwrap();
    let input: Input<[u8; 0]> = Input::Receive(Frame::StreamDataBlocked(9, 0));
    let (id, sending) = input.peer_name().unwrap();
    let PeerAdmission::New(mut batch) = names.prepare(false, id, sending) else {
        panic!("expected server-initiated bidirectional names");
    };
    assert!(names.commit(&batch));
    assert!(!names.commit(&batch));
    assert!(batch.holds());
    assert_eq!(batch.next(), Some(1));
    assert_eq!(batch.next(), Some(5));
    assert_eq!(batch.next(), Some(9));
    assert!(!batch.holds());
    assert_eq!(batch.next(), None);
    assert!(matches!(
        names.prepare(false, 5, false),
        PeerAdmission::Existing
    ));
}

#[test]
fn direction_and_limits_are_checked_before_advancing() {
    let mut names = Names::new(1).unwrap();
    assert!(matches!(
        names.prepare(false, 3, true),
        PeerAdmission::StreamState
    ));
    assert!(matches!(
        names.prepare(false, 7, false),
        PeerAdmission::StreamLimit
    ));
    assert!(matches!(
        names.prepare(false, 1 << 62, false),
        PeerAdmission::Encoding
    ));
    assert!(matches!(
        names.prepare(false, 3, false),
        PeerAdmission::New(_)
    ));
    assert!(names.extend(2));
    assert!(names.extend(0));
    assert!(!names.extend((1 << 60) + 1));
    assert!(matches!(
        names.prepare(false, 7, false),
        PeerAdmission::New(_)
    ));
    assert!(matches!(
        names.prepare(false, 11, false),
        PeerAdmission::StreamLimit
    ));
}

#[test]
fn local_open_reports_exhaustion_until_credit_arrives() {
    let mut names = Names::new(2).unwrap();
    assert!(matches!(
        names.prepare(true, 3, true),
        PeerAdmission::StreamState
    ));
    assert!(matches!(
        names.open(true, false, Direction::Uni),
        LocalOpen::Opened(3)
    ));
    assert!(matches!(
        names.open(true, false, Direction::Uni),
        LocalOpen::Opened(7)
    ));
    assert!(matches!(
        names.open(true, false, Direction::Uni),
        LocalOpen::Blocked(2)
    ));
    assert!(names.extend(3));
    assert!(matches!(
        names.open(true, false, Direction::Uni),
        LocalOpen::Opened(11)
    ));
    assert!(matches!(
        names.prepare(true, 7, true),
        PeerAdmission::Existing
    ));
    assert!(matches!(
        names.open(true, true, Direction::Uni),
        LocalOpen::Closed
    ));
}

#[test]
fn maximum_peer_identifier_drains_without_wrapping() {
    let mut names = Names::new(1 << 60).unwrap();
    let last = (1 << 62) - 1;
    let PeerAdmission::New(batch) = names.prepare(false, last - 4, false) else {
        panic!("expected the first batch");
    };
    assert!(names.commit(&batch));
    let PeerAdmission::New(mut batch) = names.prepare(false, last, false) else {
        panic!("expected the last name");
    };
    assert!(names.commit(&batch));
    assert_eq!(batch.next(), Some(last));
    assert_eq!(batch.next(), None);
    assert!(matches!(
        names.prepare(false, last, false),
        PeerAdmission::Existing
    ));
}

fn parameters(bidi: u64, uni: u64) -> Parameters {
    Parameters {
        max_data: 4096,
        bidi_local: 256,
        bidi_remote: 512,
        uni: 1024,
        streams_bidi: bidi,
        streams_uni: uni,
    }
}

#[test]
fn stream_control_routes_credit_to_the_right_lanes() {
    for server in [false, true] {
        let own = u64::from(server);
        let other = 1 - own;
        let mut control =
            Control::new(server, parameters(3, 0), parameters(1, 0), 10, config(8192)).unwrap();
        let limits = control.initial_limits(own);
        assert_eq!(
            (limits.send, limits.receive, limits.window),
            (512, 256, 8192)
        );
        let limits = control.initial_limits(other);
        assert_eq!((limits.send, limits.receive), (256, 512));
        let limits = control.initial_limits(own + 2);
        assert_eq!((limits.send, limits.receive), (1024, 0));
        let limits = control.initial_limits(other + 2);
        assert_eq!((limits.send, limits.receive), (0, 1024));

        assert!(matches!(control.open(Direction::Bidi), LocalOpen::Opened(id) if id == own));
        assert!(matches!(
            control.open(Direction::Bidi),
            LocalOpen::Blocked(1)
        ));
        assert!(control.transmit_streams_blocked(Direction::Bidi, 1));
        // RFC 9000 section 4.6: the limit stays within what the application
        // accepts and the rows free for the new names.
        assert!(!control.transmit_max_streams(Direction::Bidi, 4, 0));
        assert!(control.accept(Direction::Bidi, 5));
        assert!(!control.transmit_max_streams(Direction::Bidi, 5, 0));
        assert!(!control.transmit_max_streams(Direction::Bidi, 4, 1));
        assert!(!control.transmit_max_streams(Direction::Bidi, 4, 5));
        assert!(control.transmit_max_streams(Direction::Bidi, 4, 0));
        assert!(control.transmit_streams_blocked(Direction::Bidi, 1));
        assert!(matches!(
            control.receive_max_streams(Direction::Bidi, 2),
            Receive::Quiet
        ));
        assert!(!control.transmit_streams_blocked(Direction::Bidi, 1));
        assert!(matches!(control.open(Direction::Bidi), LocalOpen::Opened(id) if id == 4 + own));
        assert!(!control.transmit_streams_blocked(Direction::Bidi, 2));

        let Receive::Opened(mut opened) = control.receive_stream_data_blocked(12 + other, 0) else {
            panic!("expected the advertised four peer streams");
        };
        for i in 0..4 {
            assert_eq!(opened.next(), Some(4 * i + other));
        }
        assert_eq!(opened.next(), None);
        assert!(matches!(
            control.receive_stream_data_blocked(other, 0),
            Receive::Quiet
        ));
        assert!(matches!(
            control.receive_stream_data_blocked(16 + other, 0),
            Receive::StreamLimitError
        ));
        assert!(matches!(control.open(Direction::Bidi), LocalOpen::Closed));
        assert!(!control.close());
    }
}

#[test]
fn stream_control_does_not_take_invalid_local_actions() {
    assert!(Control::new(false, parameters(1, 0), parameters(1, 0), 0, config(8192)).is_none());
    assert!(
        Control::new(
            false,
            parameters((1 << 60) + 1, 0),
            parameters(1, 0),
            10,
            config(8192)
        )
        .is_none()
    );
    let mut control =
        Control::new(false, parameters(1, 0), parameters(1, 0), 10, config(8192)).unwrap();
    assert!(control.tick(u64::MAX, 8));
    assert!(!control.tick(1, 8));
    assert!(control.tick(0, 7));
    assert!(!control.transmit_max_data(1 << 62, u64::MAX));
    assert_eq!(control.max_data_cap(2), 8194);
    assert!(control.transmit_max_data(8194, 2));
    assert!(!control.transmit_max_data(8195, 2));
    assert_eq!(control.max_data_cap(u64::MAX), (1 << 62) - 1);
    assert!(control.transmit_max_data((1 << 62) - 1, u64::MAX));
    assert!(control.accept(Direction::Uni, u64::MAX));
    assert!(!control.transmit_max_streams(Direction::Uni, (1 << 60) + 1, 0));
    assert!(matches!(
        control.open(Direction::Uni),
        LocalOpen::Blocked(0)
    ));
    control.cancel_open(Direction::Uni);
    assert!(!control.transmit_streams_blocked(Direction::Uni, 0));
    assert!(matches!(
        control.receive_max_data(1 << 62),
        Receive::EncodingError
    ));
    assert!(!control.accept(Direction::Uni, 1));
    assert!(matches!(control.receive_max_data(1 << 62), Receive::Quiet));
}

fn config(receive_window: u64) -> Config {
    Config {
        receive_window,
        connection_window: receive_window,
        send: SendLimits {
            slots: 16,
            bytes: 65536,
            segment: 16384,
            backing: 65536,
        },
        live_capacity: [4; 4],
    }
}

#[test]
fn constructor_rejects_configuration_that_cannot_back_initial_credit() {
    let valid = |c| Control::new(false, parameters(1, 0), parameters(1, 0), 10, c).is_some();
    assert!(valid(Config {
        connection_window: 4096,
        ..config(1024)
    }));
    assert!(!valid(Config {
        connection_window: 4095,
        ..config(1024)
    }));
    assert!(!valid(Config {
        connection_window: 4096,
        ..config(1023)
    }));
    let rows = |live_capacity| {
        Control::new(
            false,
            parameters(3, 2),
            parameters(1, 0),
            10,
            Config {
                live_capacity,
                ..config(8192)
            },
        )
        .is_some()
    };
    assert!(rows([3, 3, 2, 2]));
    for short in [[2, 3, 2, 2], [3, 2, 2, 2], [3, 3, 1, 2], [3, 3, 2, 1]] {
        assert!(!rows(short));
    }
    for send in [
        SendLimits {
            slots: 0,
            ..config(1024).send
        },
        SendLimits {
            segment: 0,
            ..config(1024).send
        },
        SendLimits {
            bytes: 16383,
            ..config(1024).send
        },
    ] {
        assert!(!valid(Config {
            send,
            connection_window: 4096,
            ..config(1024)
        }));
    }
}
