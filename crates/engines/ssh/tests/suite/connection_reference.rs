//! Authentication and connection scenarios from russh's tests
//! (tests/test_window_adjust.rs, tests/test_keepalive_before_auth.rs,
//! src/tests.rs) and OpenSSH's regression tests (regress/exit-status.sh,
//! regress/connect.sh, channels.c's receive checks), checked against what
//! RFC 4252 and RFC 4254 require.

use crate::support;

use support::*;

/// The channel's state in the engine.
fn chan(e: &Engine, id: u32) -> &fictionet_engine_ssh::Channel<Buf> {
    e.channels().get(id as usize).expect("the channel is open")
}

/// The bytes of every CHANNEL_DATA to `peer` in `out`.
fn data_to(out: &[Msg<Buf, u64>], peer: u32) -> Vec<u8> {
    out.iter()
        .filter_map(|m| match m {
            Msg::ChannelData { recipient, data } if *recipient == peer => {
                Some(data.as_ref().to_vec())
            }
            _ => None,
        })
        .flatten()
        .collect()
}

/// Reads every buffered segment of channel `id`, each whole, and returns the
/// bytes the application was given.
fn read_all(e: &mut Engine, id: u32) -> Vec<u8> {
    let mut got = Vec::new();
    while !e.is_closed() {
        let front = e
            .channels()
            .get(id as usize)
            .and_then(|c| c.buffered.front())
            .map(|s| s.bytes.as_ref().len());
        match front {
            Some(n) if n > 0 => accepted(e, Command::Read { id, bytes: n }),
            _ => break,
        }
        got.extend(delivered(&notices(e), id));
    }
    got
}

/// The data notices for channel `id`, joined.
fn delivered(notices: &[Notice<Buf>], id: u32) -> Vec<u8> {
    notices
        .iter()
        .filter_map(|n| match n {
            Notice::Data { id: c, bytes, .. } if *c == id => Some(bytes.as_ref().to_vec()),
            _ => None,
        })
        .flatten()
        .collect()
}

// RFC 4252 section 4: the authentication timeout. russh
// tests/test_keepalive_before_auth.rs inactivity_timeout_applies_before_authentication;
// OpenSSH LoginGraceTime.

/// RFC 4252 section 4: "The server SHOULD have a timeout for authentication
/// and disconnect if the authentication has not been accepted within the
/// timeout period." Before authentication the server disconnects once the
/// timeout has passed, and not before.
#[test]
fn unauthenticated_connection_ends_at_the_timeout() {
    let mut e = auth_started();
    let timeout = settings().auth_timeout;
    e.step(Time(e.now().0 + (timeout - 1) * 1000));
    flush(&mut e);
    assert!(!e.is_closed(), "not before the timeout");
    e.step(Time(e.now().0 + 1000));
    let out = messages(&mut e);
    assert!(e.is_closed());
    assert!(out.iter().any(|m| matches!(m, Msg::Disconnect { .. })));
}

/// RFC 4252 section 4: the timeout covers authentication only; an
/// authenticated connection idles past it.
#[test]
fn authenticated_connection_outlives_the_timeout() {
    let mut e = connected();
    let timeout = settings().auth_timeout;
    e.step(Time(e.now().0 + timeout * 1000));
    flush(&mut e);
    assert!(!e.is_closed());
}

/// RFC 4252 section 4: "the implementation SHOULD limit the number of failed
/// authentication attempts ... If the threshold is exceeded, the server
/// SHOULD disconnect." OpenSSH MaxAuthTries. Failures below the limit are
/// answered with USERAUTH_FAILURE and the connection stays; once a failure
/// passes the limit the connection ends with a DISCONNECT, never a success.
#[test]
fn failed_attempts_past_the_limit_disconnect() {
    let limit = 3;
    let mut s = server();
    s.settings.max_failures = limit;
    let mut e = s.auth_started();
    let wrong = || AuthMethod::Password {
        password: b(b"wrong"),
    };
    let mut answers = Vec::new();
    for _ in 0..limit - 1 {
        let out = auth(&mut e, b"alice", b"ssh-connection", wrong());
        failure(&out, false);
        answers.extend(out);
        assert!(
            !e.is_closed(),
            "a failure below the limit keeps the connection"
        );
    }
    for _ in 0..2 {
        if !e.is_closed() {
            answers.extend(auth(&mut e, b"alice", b"ssh-connection", wrong()));
        }
    }
    assert!(
        e.is_closed(),
        "the connection ends once the limit is passed"
    );
    assert!(!answers.iter().any(|m| matches!(m, Msg::UserauthSuccess)));
    assert!(answers.iter().any(|m| matches!(m, Msg::Disconnect { .. })));
}

// RFC 4253 section 11.3: DEBUG display.

/// RFC 4253 section 11.3: a DEBUG with always_display TRUE "SHOULD be
/// displayed"; otherwise "it SHOULD NOT be displayed unless debugging
/// information has been explicitly requested". Neither is answered.
#[test]
fn debug_is_shown_only_when_always_display_is_set() {
    let mut e = connected();
    receive(
        &mut e,
        Msg::Debug {
            always: false,
            text: b(b"quiet"),
            lang: b(b""),
        },
    );
    assert!(
        !notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::Display { .. }))
    );
    receive(
        &mut e,
        Msg::Debug {
            always: true,
            text: b(b"shown"),
            lang: b(b""),
        },
    );
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::Display { text } if text.as_ref() == b"shown"))
    );
    assert!(messages(&mut e).is_empty(), "DEBUG gets no reply");
    assert!(!e.is_closed());
}

// RFC 4254 section 5.2: windows. russh tests/test_window_adjust.rs and
// src/tests.rs test_channel_window_size; OpenSSH channels.c
// channel_input_window_adjust.

/// russh closing_a_channel_with_its_window_used_up_does_not_stall_the_session:
/// windows are per channel (RFC 4254 section 5.2), so a channel whose window
/// the server has used up, and that the client then closes, leaves the other
/// channels sending.
#[test]
fn closing_a_channel_with_its_window_used_up_does_not_stall_the_session() {
    let mut e = connected();
    let full = channel(&mut e, 17, 16, 16);
    let other = channel(&mut e, 18, 64, 32);
    accepted(
        &mut e,
        Command::SendData {
            id: full,
            code: None,
            bytes: b(&[1; 16]),
        },
    );
    messages(&mut e);
    assert_eq!(chan(&e, full).send_window, 0);
    process(&mut e, Msg::ChannelClose { recipient: full });
    let out = messages(&mut e);
    assert!(
        out.iter()
            .any(|m| matches!(m, Msg::ChannelClose { recipient: 17 }))
    );
    accepted(
        &mut e,
        Command::SendData {
            id: other,
            code: None,
            bytes: b(&[2; 32]),
        },
    );
    assert_eq!(data_to(&messages(&mut e), 18), [2; 32]);
    assert!(!e.is_closed());
}

/// RFC 4254 section 5.2: "Implementations MUST correctly handle window sizes
/// of up to 2^32 - 1 bytes." A peer window of 2^32 - 1 takes data in packets
/// of the peer's maximum, and each one takes exactly its length from the
/// window.
#[test]
fn the_largest_window_is_handled() {
    let mut e = connected();
    let id = channel(&mut e, 17, u32::MAX, 32);
    let mut sent = 0u32;
    for round in 0..4u8 {
        accepted(
            &mut e,
            Command::SendData {
                id,
                code: None,
                bytes: b(&[round; 32]),
            },
        );
        sent += 32;
        assert_eq!(chan(&e, id).send_window, u32::MAX - sent);
    }
    assert_eq!(data_to(&messages(&mut e), 17).len(), 128);
}

/// RFC 4254 section 5.2: "The window MUST NOT be increased above 2^32 - 1
/// bytes." A WINDOW_ADJUST past that limit breaks the sender's rule; OpenSSH
/// (channels.c) treats it as fatal. The window must not wrap around to a
/// small value: the engine either keeps a window no smaller than before or
/// ends the connection.
#[test]
fn window_adjust_past_the_limit_does_not_wrap() {
    let mut e = connected();
    let id = channel(&mut e, 17, u32::MAX - 10, 32);
    process(
        &mut e,
        Msg::ChannelWindowAdjust {
            recipient: id,
            bytes: 100,
        },
    );
    flush(&mut e);
    assert!(e.is_closed() || chan(&e, id).send_window >= u32::MAX - 10);
}

/// russh test_channel_window_size: output blocked by an empty window goes
/// out once the peer adjusts it, up to the new window and no further (RFC
/// 4254 section 5.2: "The maximum amount of data allowed is determined by
/// the maximum packet size for the channel, and the current window size,
/// whichever is smaller").
#[test]
fn window_adjust_releases_blocked_output() {
    let mut e = connected();
    let id = channel(&mut e, 17, 0, 32);
    let one = || Command::SendData {
        id,
        code: None,
        bytes: b(b"x"),
    };
    assert!(matches!(
        e.take_above(e.now(), one()),
        Err(TakeError::Refused)
    ));
    process(
        &mut e,
        Msg::ChannelWindowAdjust {
            recipient: id,
            bytes: 10,
        },
    );
    accepted(
        &mut e,
        Command::SendData {
            id,
            code: None,
            bytes: b(&[7; 10]),
        },
    );
    assert!(matches!(
        e.take_above(e.now(), one()),
        Err(TakeError::Refused)
    ));
    assert_eq!(data_to(&messages(&mut e), 17), [7; 10]);
    process(
        &mut e,
        Msg::ChannelWindowAdjust {
            recipient: id,
            bytes: 1,
        },
    );
    accepted(&mut e, one());
    assert_eq!(data_to(&messages(&mut e), 17), b"x");
}

/// RFC 4254 section 5.2: data within the window and within the maximum
/// packet size reaches the application whole and in order, across packets
/// of both kinds and across reads smaller than a packet (russh
/// tests/test_data_stream.rs).
#[test]
fn received_data_is_delivered_in_order() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    let mut sent = Vec::new();
    for round in 0..3u8 {
        let chunk = [round; 20];
        process(
            &mut e,
            Msg::ChannelData {
                recipient: id,
                data: b(&chunk),
            },
        );
        sent.extend_from_slice(&chunk);
        let mut got = Vec::new();
        for _ in 0..4 {
            accepted(&mut e, Command::Read { id, bytes: 5 });
            got.extend(delivered(&notices(&mut e), id));
        }
        assert_eq!(got, chunk);
        accepted(&mut e, Command::GrantWindow { id, bytes: 20 });
        messages(&mut e);
    }
    assert_eq!(sent.len(), 60);
    assert!(!e.is_closed());
}

/// RFC 4254 section 5.2: "Both parties MAY ignore all extra data sent after
/// the allowed window is empty." The application never receives more than
/// the window allowed.
#[test]
fn data_past_the_window_never_reaches_the_application() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    process(
        &mut e,
        Msg::ChannelData {
            recipient: id,
            data: b(&[1; 32]),
        },
    );
    process(
        &mut e,
        Msg::ChannelData {
            recipient: id,
            data: b(&[2; 30]),
        },
    );
    if !e.is_closed() {
        process(
            &mut e,
            Msg::ChannelData {
                recipient: id,
                data: b(&[3; 8]),
            },
        );
    }
    let got = read_all(&mut e, id);
    assert!(got.len() <= 64);
    if !e.is_closed() {
        assert_eq!(&got[..62], &[[1u8; 32].as_slice(), &[2u8; 30]].concat()[..]);
    }
}

/// RFC 4254 section 5.1: "The 'maximum packet size' specifies the maximum
/// size of an individual data packet that can be sent to the sender."
/// CHANNEL_DATA larger than the maximum the server announced is not handed
/// to the application as it is: the engine refuses it.
#[test]
fn data_larger_than_the_announced_maximum_is_refused() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    let own_max = chan(&e, id).own_max;
    process(
        &mut e,
        Msg::ChannelData {
            recipient: id,
            data: b(&vec![9; own_max as usize + 1]),
        },
    );
    flush(&mut e);
    let got = read_all(&mut e, id);
    assert!(got.len() <= own_max as usize);
}

/// OpenSSH channels.c (channel_lookup, "unknown channel"): CHANNEL_DATA for a
/// channel number the server never gave out names no channel (RFC 4254
/// section 5.1: the recipient is a number the receiver allocated). Nothing
/// reaches the application.
#[test]
fn data_for_an_unknown_channel_reaches_no_application() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    process(
        &mut e,
        Msg::ChannelData {
            recipient: id + 7,
            data: b(b"stray"),
        },
    );
    flush(&mut e);
    assert!(read_all(&mut e, id).is_empty());
    assert!(
        !notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::Data { .. }))
    );
}

/// RFC 4254 section 5.1: an open the server cannot hold fails with
/// CHANNEL_OPEN_FAILURE to the client's sender number, the connection goes
/// on, and closing a channel makes room for a new one (section 5.3: the
/// number may be reused once closed both ways).
#[test]
fn opens_past_the_channel_limit_fail_and_room_returns() {
    let mut e = connected();
    let limit = settings().channel_limit as u32;
    let ids: Vec<u32> = (0..limit)
        .map(|n| channel(&mut e, 100 + n, 64, 32))
        .collect();
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 999,
            window: 64,
            max_packet: 32,
            kind: Box::new(ChanType::Session),
        },
    );
    let out = messages(&mut e);
    assert!(
        out.iter()
            .any(|m| matches!(m, Msg::ChannelOpenFailure { recipient: 999, .. }))
    );
    assert!(!e.is_closed());
    accepted(&mut e, Command::CloseChannel { id: ids[0] });
    messages(&mut e);
    process(&mut e, Msg::ChannelClose { recipient: ids[0] });
    accepted(&mut e, Command::Retire { id: ids[0] });
    notices(&mut e);
    messages(&mut e);
    channel(&mut e, 1000, 64, 32);
    assert!(!e.is_closed());
}

// RFC 4254 section 6: sessions. OpenSSH regress/exit-status.sh,
// regress/exit-status-signal.sh; russh src/tests.rs
// test_server_receives_close_on_client_close.

/// The terminal dimensions a request gave, as the application sees them.
fn terminal(notices: &[Notice<Buf>]) -> Option<(Option<Dimension>, Option<Dimension>)> {
    notices.iter().find_map(|n| match n {
        Notice::Terminal { width, height, .. } => Some((*width, *height)),
        _ => None,
    })
}

use fictionet_engine_ssh::Dimension;

/// RFC 4254 section 6.2: "Zero dimension parameters MUST be ignored. The
/// character/row dimensions override the pixel dimensions (when nonzero)."
#[test]
fn pty_dimensions_follow_the_rfc_precedence() {
    let cases = [
        (
            (80, 24, 640, 480),
            (
                Some(Dimension::Characters(80)),
                Some(Dimension::Characters(24)),
            ),
        ),
        (
            (0, 0, 640, 480),
            (Some(Dimension::Pixels(640)), Some(Dimension::Pixels(480))),
        ),
        ((0, 0, 0, 0), (None, None)),
        (
            (80, 0, 0, 480),
            (
                Some(Dimension::Characters(80)),
                Some(Dimension::Pixels(480)),
            ),
        ),
    ];
    for ((cols, rows, width, height), expected) in cases {
        let mut e = connected();
        let id = channel(&mut e, 17, 64, 32);
        request(
            &mut e,
            id,
            true,
            ChanReq::PtyReq {
                term: b(b"xterm"),
                cols,
                rows,
                width,
                height,
                modes: b(b"\0"),
            },
        );
        notices(&mut e);
        accepted(&mut e, Command::AnswerRequest { id, accepted: true });
        assert_eq!(terminal(&notices(&mut e)), Some(expected));
    }
}

/// RFC 4254 section 6.7: window-change carries the same dimensions with the
/// same rules, and "A response SHOULD NOT be sent to this message."
#[test]
fn window_change_dimensions_follow_the_rfc_precedence() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    request(
        &mut e,
        id,
        false,
        ChanReq::WindowChange {
            cols: 0,
            rows: 50,
            width: 1024,
            height: 0,
        },
    );
    assert_eq!(
        terminal(&notices(&mut e)),
        Some((
            Some(Dimension::Pixels(1024)),
            Some(Dimension::Characters(50))
        ))
    );
    assert!(
        !messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelSuccess { .. } | Msg::ChannelFailure { .. }))
    );
}

/// OpenSSH regress/exit-status-signal.sh; RFC 4254 section 6.10: a command
/// killed by a signal reports exit-signal, with want reply FALSE, before the
/// server's CLOSE.
#[test]
fn exit_signal_precedes_close() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    request(
        &mut e,
        id,
        true,
        ChanReq::Exec {
            command: b(b"sleep 99"),
        },
    );
    notices(&mut e);
    accepted(&mut e, Command::AnswerRequest { id, accepted: true });
    messages(&mut e);
    accepted(
        &mut e,
        Command::ProgramExit {
            id,
            exit: ChanReq::ExitSignal {
                label: b(b"TERM"),
                core: false,
                message: b(b""),
                lang: b(b""),
            },
        },
    );
    accepted(&mut e, Command::CloseAfterExit { id });
    let out = messages(&mut e);
    let signal = out.iter().position(|m| {
        matches!(m, Msg::ChannelRequest { recipient: 17, want_reply: false, request }
            if matches!(**request, ChanReq::ExitSignal { .. }))
    });
    let close = out
        .iter()
        .position(|m| matches!(m, Msg::ChannelClose { recipient: 17 }));
    assert!(signal.is_some() && close.is_some());
    assert!(signal < close);
}

/// OpenSSH regress/envpass.sh (AcceptEnv); RFC 4254 section 6.4: "It is
/// recommended that implementations either maintain a list of allowable
/// variable names or only set environment variables after the server process
/// has dropped sufficient privileges." Even when the application accepts, a
/// variable outside the allowed list, in a server that keeps its privileges,
/// is refused with CHANNEL_FAILURE (section 5.4); an allowed one gets
/// CHANNEL_SUCCESS.
#[test]
fn environment_variables_follow_the_allowed_list() {
    for allowed in [false, true] {
        let mut s = server();
        s.world.environment = allowed;
        let mut e = s.connected();
        let id = channel(&mut e, 17, 64, 32);
        request(
            &mut e,
            id,
            true,
            ChanReq::Env {
                label: b(b"LC_ALL"),
                value: b(b"C"),
            },
        );
        notices(&mut e);
        accepted(&mut e, Command::AnswerRequest { id, accepted: true });
        let out = messages(&mut e);
        let refused = out
            .iter()
            .any(|m| matches!(m, Msg::ChannelFailure { recipient: 17 }));
        let granted = out
            .iter()
            .any(|m| matches!(m, Msg::ChannelSuccess { recipient: 17 }));
        assert_eq!((refused, granted), (!allowed, allowed));
    }
}

/// russh test_server_receives_close_on_client_close; RFC 4254 section 5.3:
/// the client's CLOSE reaches the application and is answered once.
#[test]
fn client_close_reaches_the_application() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    process(&mut e, Msg::ChannelEof { recipient: id });
    accepted(&mut e, Command::DeliverEof { id });
    process(&mut e, Msg::ChannelClose { recipient: id });
    let out = messages(&mut e);
    accepted(&mut e, Command::Retire { id });
    let closes = out
        .iter()
        .filter(|m| matches!(m, Msg::ChannelClose { recipient: 17 }))
        .count();
    assert_eq!(closes, 1);
    let shown = notices(&mut e);
    assert!(
        shown
            .iter()
            .any(|n| matches!(n, Notice::Eof { id: c } if *c == id))
    );
    assert!(
        shown
            .iter()
            .any(|n| matches!(n, Notice::Closed { id: c } if *c == id))
    );
}

/// russh src/tests.rs channel_open_after_peer_kexinit_during_rekey_is_rejected;
/// RFC 4253 section 7.1: once a party has sent KEXINIT, until it has sent
/// NEWKEYS it "MUST NOT send any messages other than" transport generic,
/// negotiation and key exchange messages. A client that opens a channel
/// after its KEXINIT breaks that rule; russh ends the connection. Either
/// way the server is bound by the same rule: it answers no open between its
/// own KEXINIT and its own NEWKEYS, even when the application accepts at
/// once. Every packet the server sends in that span is a transport message
/// (numbers 1 to 49).
#[test]
fn no_open_answer_between_the_server_kexinit_and_its_newkeys() {
    let mut e = connected();
    receive(&mut e, Msg::Kexinit(Box::new(offer())));
    let mut during = messages(&mut e);
    assert!(during.iter().any(|m| matches!(m, Msg::Kexinit(_))));
    receive(
        &mut e,
        Msg::ChannelOpen {
            sender: 17,
            window: 64,
            max_packet: 32,
            kind: Box::new(ChanType::Session),
        },
    );
    e.process_all();
    for n in notices(&mut e) {
        if let Notice::OpenRequested { id, .. } = n {
            let _ = e.take_above(
                e.now(),
                Command::AnswerOpen {
                    id,
                    accepted: true,
                    reason: 1,
                },
            );
        }
    }
    during.extend(messages(&mut e));
    if !e.is_closed() {
        receive(&mut e, Msg::KexdhInit { e: power(2, 4242) });
        for out in flush(&mut e) {
            if let TransportOutput::Packet(p) = out {
                let newkeys = matches!(p.message, Msg::Newkeys);
                during.push(p.message);
                if newkeys {
                    break;
                }
            }
        }
    }
    let newkeys = during
        .iter()
        .position(|m| matches!(m, Msg::Newkeys))
        .unwrap_or(during.len());
    assert!(
        during[..newkeys].iter().all(|m| m.number() < 50),
        "only transport messages before the server's NEWKEYS"
    );
}
