use super::*;
use fictionet_core::FromIter;

fn peer<const N: usize>(m: &mut Http2<N>, input: Input) {
    SM::<Input>::step(m, Time(1), &mut FromIter(core::iter::once(input)));
}

fn command<const N: usize>(m: &mut Http2<N>, input: Command) {
    SM::<Command>::step(m, Time(1), &mut FromIter(core::iter::once(input)));
}

fn headers(stream: u32, end_stream: bool) -> Input {
    Input::Frame {
        stream,
        message: Message::Headers { end_stream },
    }
}

fn reset(stream: u32) -> Input {
    Input::Frame {
        stream,
        message: Message::Reset {
            error: ErrorCode::Cancel,
        },
    }
}

fn wire<const N: usize>(m: &mut Http2<N>) -> Option<Wire> {
    Source::<Wire>::next(m)
}
fn event<const N: usize>(m: &mut Http2<N>) -> Option<Event> {
    Source::<Event>::next(m)
}

fn client<const N: usize>(m: &mut Http2<N>) -> u32 {
    command(m, Command::Open { end_stream: false });
    let Some(Event::Opened { stream }) = event(m) else {
        panic!("opening makes a name");
    };
    assert!(matches!(
        wire(m),
        Some(Wire::Frame {
            message: Message::Headers { .. },
            ..
        })
    ));
    stream
}

fn credit<const N: usize>(m: &mut Http2<N>, id: u32) -> u32 {
    while let Some(e) = event(m) {
        if let Event::Writable { stream, more } = e {
            assert!(stream == id);
            return more;
        }
    }
    panic!("an open writable stream has credit")
}

#[test]
fn local_refusal_preserves_table_and_names() {
    for limit in 0..=3 {
        let mut m = Http2::<4>::new(Role::Client, 3, 10);
        peer(&mut m, Input::PeerLimit(limit));
        for _ in 0..limit {
            client(&mut m);
        }
        let high = m.local_high;
        let active = m.active_streams(true);
        let vacant = m.vacancy();
        command(&mut m, Command::Open { end_stream: false });
        assert!(m.local_high == high && m.active_streams(true) == active && m.vacancy() == vacant);
    }
}

#[test]
fn resets_release_capacity_and_names_never_repeat() {
    let mut m = Http2::<2>::new(Role::Client, 1, 10);
    let mut previous = 0;
    for _ in 0..128 {
        let id = client(&mut m);
        assert!(id > previous);
        previous = id;
        let active = m.active_streams(true);
        peer(&mut m, reset(id));
        assert!(m.active_streams(true) < active);
        assert!(matches!(event(&mut m), Some(Event::Reset { .. })));
        let high = m.local_high;
        let vacant = m.vacancy();
        command(
            &mut m,
            Command::Write {
                stream: id,
                bytes: alloc::vec![1],
            },
        );
        command(&mut m, Command::Reset { stream: id });
        peer(&mut m, reset(id));
        assert!(m.local_high == high && m.vacancy() == vacant);
    }
}

#[test]
fn half_closed_streams_use_concurrency_until_both_ends_close() {
    let mut m = Http2::<3>::new(Role::Client, 2, 10);
    peer(&mut m, Input::PeerLimit(1));
    command(&mut m, Command::Open { end_stream: true });
    let Some(Event::Opened { stream }) = event(&mut m) else {
        panic!("open is reported");
    };
    wire(&mut m);
    let high = m.local_high;
    command(&mut m, Command::Open { end_stream: false });
    assert!(m.local_high == high);
    peer(&mut m, headers(stream, true));
    assert!(m.active_streams(true) < 1);
    while event(&mut m).is_some() {}
    let next = client(&mut m);
    assert!(next > high);
}

#[test]
fn reservations_do_not_count_but_activation_needs_concurrency() {
    let mut m = Http2::<4>::new(Role::Server, 3, 10);
    peer(&mut m, headers(1, false));
    event(&mut m);
    command(
        &mut m,
        Command::Answer {
            stream: 1,
            end_stream: false,
        },
    );
    wire(&mut m);
    peer(&mut m, Input::PeerLimit(0));
    command(&mut m, Command::Promise { stream: 1 });
    let Some(Event::Opened { stream }) = event(&mut m) else {
        panic!("reservation is reported");
    };
    assert!(matches!(m.state(stream), Ok(State::ReservedLocal)));
    assert!(matches!(
        wire(&mut m),
        Some(Wire::Frame {
            message: Message::PushPromise { .. },
            ..
        })
    ));
    command(
        &mut m,
        Command::Answer {
            stream,
            end_stream: true,
        },
    );
    assert!(matches!(m.state(stream), Ok(State::ReservedLocal)));
    peer(&mut m, Input::PeerLimit(1));
    command(
        &mut m,
        Command::Answer {
            stream,
            end_stream: true,
        },
    );
    assert!(matches!(
        wire(&mut m),
        Some(Wire::Frame {
            message: Message::Headers { .. },
            ..
        })
    ));
    assert!(matches!(m.state(stream), Ok(State::Closed)));
}

#[test]
fn refusal_occupies_a_row_until_reset_is_pulled_and_blocks_input() {
    let mut m = Http2::<2>::new(Role::Server, 0, 10);
    let mut source =
        FromIter([headers(1, false), headers(3, false), headers(5, false)].into_iter());
    SM::<Input>::step(&mut m, Time(1), &mut source);
    assert!(matches!(m.state(1), Ok(State::Refused)));
    assert!(matches!(m.state(3), Ok(State::Refused)));
    let left = source.0.len();
    assert!(left > 0);
    SM::<Input>::step(&mut m, Time(2), &mut source);
    assert!(source.0.len() == left);
    assert!(matches!(
        wire(&mut m),
        Some(Wire::Frame {
            message: Message::Reset {
                error: ErrorCode::RefusedStream
            },
            ..
        })
    ));
    SM::<Input>::step(&mut m, Time(2), &mut source);
    assert!(source.0.len() < left);
    command(&mut m, Command::LocalLimit(2));
    while wire(&mut m).is_some() {}
    for id in [1, 3, 5] {
        peer(&mut m, headers(id, false));
        assert!(matches!(m.state(id), Ok(State::Closed)));
    }
}

#[test]
fn spare_refusal_row_preserves_live_stream_progress() {
    let mut m = Http2::<3>::new(Role::Server, u32::MAX, 10);
    peer(&mut m, headers(1, false));
    peer(&mut m, headers(3, false));
    peer(&mut m, headers(5, false));
    assert!(matches!(m.state(5), Ok(State::Refused)));
    while wire(&mut m).is_some() {}
    let count = m.active_streams(false);
    peer(&mut m, reset(1));
    assert!(m.active_streams(false) < count);
}

#[test]
fn lowered_limits_preserve_existing_streams() {
    let mut m = Http2::<4>::new(Role::Client, 3, 10);
    let id = client(&mut m);
    let state = m.state(id);
    peer(&mut m, Input::PeerLimit(0));
    assert!(m.state(id) == state);
    let high = m.local_high;
    command(&mut m, Command::Open { end_stream: false });
    assert!(m.local_high == high);
}

#[test]
fn invalid_identifiers_and_idle_resets_close_without_allocating_rows() {
    for id in [0, 1, 2, 0x8000_0000, u32::MAX] {
        let mut m = Http2::<2>::new(Role::Server, 2, 10);
        peer(&mut m, reset(id));
        assert!(m.error.is_some());
        assert!(m.vacancy().1 == m.slots.len());
        let high = m.remote_high;
        peer(&mut m, headers(3, false));
        assert!(m.remote_high == high);
    }
}

#[test]
fn priority_never_allocates_a_stream() {
    let mut m = Http2::<1>::new(Role::Server, 0, 10);
    for id in [1, 2, 0x7fff_ffff] {
        peer(
            &mut m,
            Input::Frame {
                stream: id,
                message: Message::Priority,
            },
        );
        assert!(m.vacancy().1 == m.slots.len());
        assert!(event(&mut m).is_none() && wire(&mut m).is_none());
    }
    let mut empty = Http2::<0>::new(Role::Server, 0, 10);
    let mut source = FromIter(core::iter::once(headers(1, false)));
    SM::<Input>::step(&mut empty, Time(0), &mut source);
    assert!(source.next().is_some());
}

#[test]
fn question_has_one_answer_and_a_deadline_even_if_never_pulled() {
    let mut m = Http2::<4>::new(Role::Server, 3, 5);
    peer(&mut m, headers(1, false));
    assert!(matches!(event(&mut m), Some(Event::Request { .. })));
    command(
        &mut m,
        Command::Answer {
            stream: 1,
            end_stream: false,
        },
    );
    assert!(wire(&mut m).is_some());
    command(
        &mut m,
        Command::Answer {
            stream: 1,
            end_stream: true,
        },
    );
    assert!(wire(&mut m).is_none());
    peer(&mut m, headers(3, false));
    let due = SM::<Command>::step(&mut m, Time(2), &mut FromIter(core::iter::empty()));
    assert!(matches!(due, Some(Time(t)) if t > 2));
    SM::<Command>::step(
        &mut m,
        Time(6),
        &mut FromIter(core::iter::once(Command::Answer {
            stream: 3,
            end_stream: false,
        })),
    );
    assert!(matches!(m.state(3), Ok(State::Closed)));
    let mut cancelled = false;
    while let Some(e) = event(&mut m) {
        match e {
            Event::Reset {
                stream: 3,
                error: ErrorCode::Cancel,
            } => {
                assert!(!cancelled);
                cancelled = true;
            }
            Event::Request { stream: 3 } | Event::Closed { stream: 3 } => {
                panic!("timeout ends the question")
            }
            _ => {}
        }
    }
    assert!(cancelled);
    while wire(&mut m).is_some() {}
    while event(&mut m).is_some() {}
    let high = m.remote_high;
    command(
        &mut m,
        Command::Answer {
            stream: 3,
            end_stream: false,
        },
    );
    assert!(m.remote_high == high && wire(&mut m).is_none());
}

#[test]
fn over_credit_resets_only_its_stream_and_consumes_later_commands() {
    let mut m = Http2::<4>::new(Role::Client, 3, 10);
    let a = client(&mut m);
    let b = client(&mut m);
    let amount = credit(&mut m, a);
    let mut commands = FromIter(
        [
            Command::Write {
                stream: a,
                bytes: alloc::vec![7; amount.saturating_add(1) as usize],
            },
            Command::Read {
                stream: b,
                more: usize::MAX,
            },
            Command::Reset { stream: a },
        ]
        .into_iter(),
    );
    SM::<Command>::step(&mut m, Time(2), &mut commands);
    assert!(commands.0.len() == 0);
    assert!(matches!(m.state(a), Ok(State::Closed)));
    assert!(matches!(m.state(b), Ok(State::Open)));
    assert!(matches!(event(&mut m), Some(Event::Writable { stream, .. }) if stream == b));
}

#[test]
fn connection_credit_is_reserved_once_and_window_updates_replenish_it() {
    let mut m = Http2::<4>::new(Role::Client, 3, 10);
    let a = client(&mut m);
    let b = client(&mut m);
    let amount = credit(&mut m, a);
    assert!(event(&mut m).is_none());
    let bytes = alloc::vec![9; amount as usize];
    command(
        &mut m,
        Command::Write {
            stream: a,
            bytes: bytes.clone(),
        },
    );
    let mut sent = Vec::new();
    while let Some(Wire::Frame { message, .. }) = wire(&mut m) {
        if let Message::Data { bytes, .. } = message {
            sent.extend_from_slice(&bytes);
        }
    }
    assert!(sent == bytes);
    assert!(event(&mut m).is_none());
    peer(
        &mut m,
        Input::Frame {
            stream: 0,
            message: Message::WindowUpdate { more: amount },
        },
    );
    let Some(Event::Writable { stream, more }) = event(&mut m) else {
        panic!("connection credit is reusable");
    };
    assert!(stream == b && more <= amount);
}

#[test]
fn unread_data_is_retained_and_other_streams_can_deliver() {
    let mut m = Http2::<4>::new(Role::Client, 3, 10);
    let a = client(&mut m);
    let b = client(&mut m);
    peer(&mut m, headers(a, false));
    peer(&mut m, headers(b, false));
    command(&mut m, Command::Read { stream: b, more: 2 });
    let data = alloc::vec![1, 2, 3, 4];
    for stream in [a, b] {
        peer(
            &mut m,
            Input::Frame {
                stream,
                message: Message::Data {
                    bytes: data.clone(),
                    padding: 3,
                    end_stream: true,
                },
            },
        );
    }
    let mut received = Vec::new();
    while let Some(e) = event(&mut m) {
        if let Event::Data { stream, bytes } = e {
            assert!(stream == b && bytes.len() <= 2);
            received.extend_from_slice(&bytes);
        }
    }
    assert!(data.starts_with(&received) && received.len() < data.len());
    command(
        &mut m,
        Command::Read {
            stream: b,
            more: usize::MAX,
        },
    );
    while let Some(e) = event(&mut m) {
        if let Event::Data { stream, bytes } = e {
            assert!(stream == b);
            received.extend_from_slice(&bytes);
        }
    }
    assert!(received == data);
    command(
        &mut m,
        Command::Read {
            stream: a,
            more: usize::MAX,
        },
    );
    received.clear();
    while let Some(e) = event(&mut m) {
        if let Event::Data { stream, bytes } = e {
            assert!(stream == a);
            received.extend_from_slice(&bytes);
        }
    }
    assert!(received == data);
    let before = m.recv_window;
    assert!(matches!(
        wire(&mut m),
        Some(Wire::Frame {
            stream: 0,
            message: Message::WindowUpdate { .. }
        })
    ));
    assert!(m.recv_window > before);
}

#[test]
fn settings_can_make_a_window_negative_without_revoking_granted_credit() {
    let mut m = Http2::<3>::new(Role::Client, 2, 10);
    let id = client(&mut m);
    let amount = credit(&mut m, id);
    command(
        &mut m,
        Command::Write {
            stream: id,
            bytes: alloc::vec![1; 10],
        },
    );
    wire(&mut m);
    peer(&mut m, Input::InitialWindow(0));
    command(
        &mut m,
        Command::Write {
            stream: id,
            bytes: alloc::vec![2; amount.saturating_sub(10) as usize],
        },
    );
    assert!(wire(&mut m).is_none() && m.error.is_none());
    assert!(matches!(m.state(id), Ok(State::Open)));
    peer(
        &mut m,
        Input::Frame {
            stream: id,
            message: Message::WindowUpdate { more: amount },
        },
    );
    assert!(matches!(
        wire(&mut m),
        Some(Wire::Frame {
            message: Message::Data { .. },
            ..
        })
    ));
}

#[test]
fn invalid_windows_and_excess_receive_data_have_correct_error_scope() {
    for amount in [0, MAX_WINDOW, u32::MAX] {
        let mut m = Http2::<3>::new(Role::Client, 2, 10);
        let id = client(&mut m);
        peer(
            &mut m,
            Input::Frame {
                stream: id,
                message: Message::WindowUpdate { more: amount },
            },
        );
        assert!(m.error.is_none());
        assert!(matches!(m.state(id), Ok(State::Closed)));
        let mut n = Http2::<1>::new(Role::Server, 1, 10);
        peer(
            &mut n,
            Input::Frame {
                stream: 0,
                message: Message::WindowUpdate { more: amount },
            },
        );
        assert!(n.error.is_some());
    }
    let mut m = Http2::<3>::new(Role::Client, 2, 10);
    let id = client(&mut m);
    peer(&mut m, headers(id, false));
    peer(
        &mut m,
        Input::Frame {
            stream: id,
            message: Message::Data {
                bytes: alloc::vec![1; WINDOW as usize],
                padding: 1,
                end_stream: false,
            },
        },
    );
    assert!(matches!(m.error, Some(ErrorCode::FlowControlError)));
}

#[test]
fn promises_need_a_live_server_parent_and_reset_is_the_last_event() {
    for role in [Role::Client, Role::Server] {
        let mut m = Http2::<3>::new(role, 2, 10);
        for stream in [0, 1, MAX_WINDOW, u32::MAX] {
            command(&mut m, Command::Promise { stream });
            assert!(m.vacancy().1 == m.slots.len());
            assert!(event(&mut m).is_none() && wire(&mut m).is_none());
        }
    }
    for drain_peer_first in [false, true] {
        let mut m = Http2::<3>::new(Role::Client, 2, 10);
        let id = client(&mut m);
        command(&mut m, Command::Reset { stream: id });
        if drain_peer_first {
            assert!(matches!(
                wire(&mut m),
                Some(Wire::Frame {
                    message: Message::Reset { .. },
                    ..
                })
            ));
            assert!(matches!(event(&mut m), Some(Event::Reset { .. })));
        } else {
            assert!(matches!(event(&mut m), Some(Event::Reset { .. })));
            assert!(matches!(
                wire(&mut m),
                Some(Wire::Frame {
                    message: Message::Reset { .. },
                    ..
                })
            ));
        }
        assert!(event(&mut m).is_none() && wire(&mut m).is_none());
        assert!(m.vacancy().1 == m.slots.len());
    }
}

#[test]
fn pushed_requests_wait_for_one_decision_even_when_the_response_arrives_first() {
    for accept in [false, true] {
        let mut m = Http2::<4>::new(Role::Client, 3, 10);
        let parent = client(&mut m);
        peer(
            &mut m,
            Input::Frame {
                stream: parent,
                message: Message::PushPromise { promised: 2 },
            },
        );
        let Some(Event::Promised { stream, .. }) = event(&mut m) else {
            panic!("push asks for a decision");
        };
        command(
            &mut m,
            Command::Read {
                stream,
                more: usize::MAX,
            },
        );
        let data = alloc::vec![5, 6, 7];
        peer(&mut m, headers(stream, false));
        peer(
            &mut m,
            Input::Frame {
                stream,
                message: Message::Data {
                    bytes: data.clone(),
                    padding: 0,
                    end_stream: true,
                },
            },
        );
        while let Some(e) = event(&mut m) {
            assert!(!matches!(
                e,
                Event::Response { .. }
                    | Event::Data { .. }
                    | Event::End { .. }
                    | Event::Closed { .. }
            ));
        }
        if accept {
            command(&mut m, Command::Accept { stream });
            let mut received = Vec::new();
            while let Some(e) = event(&mut m) {
                if let Event::Data { bytes, .. } = e {
                    received.extend_from_slice(&bytes);
                }
            }
            assert!(received == data);
            command(&mut m, Command::Accept { stream });
            assert!(event(&mut m).is_none());
        } else {
            SM::<Command>::step(
                &mut m,
                Time(11),
                &mut FromIter(core::iter::once(Command::Accept { stream })),
            );
            assert!(matches!(
                event(&mut m),
                Some(Event::Reset {
                    error: ErrorCode::Cancel,
                    ..
                })
            ));
            assert!(event(&mut m).is_none());
        }
    }
}

#[test]
fn no_error_reset_after_a_complete_response_keeps_the_response() {
    let mut m = Http2::<3>::new(Role::Client, 2, 10);
    let id = client(&mut m);
    let amount = credit(&mut m, id);
    command(
        &mut m,
        Command::Write {
            stream: id,
            bytes: alloc::vec![1; amount as usize],
        },
    );
    peer(&mut m, headers(id, false));
    let body = alloc::vec![4, 5, 6];
    peer(
        &mut m,
        Input::Frame {
            stream: id,
            message: Message::Data {
                bytes: body.clone(),
                padding: 0,
                end_stream: true,
            },
        },
    );
    peer(
        &mut m,
        Input::Frame {
            stream: id,
            message: Message::Reset {
                error: ErrorCode::NoError,
            },
        },
    );
    assert!(matches!(m.state(id), Ok(State::Closed)));
    while let Some(w) = wire(&mut m) {
        assert!(!matches!(
            w,
            Wire::Frame {
                message: Message::Data { .. } | Message::Reset { .. },
                ..
            }
        ));
    }
    command(
        &mut m,
        Command::Read {
            stream: id,
            more: usize::MAX,
        },
    );
    let mut received = Vec::new();
    let mut ended = false;
    let mut closed = false;
    while let Some(e) = event(&mut m) {
        match e {
            Event::Data { bytes, .. } => received.extend_from_slice(&bytes),
            Event::End { .. } => ended = true,
            Event::Closed { .. } => closed = true,
            Event::Reset { .. } => panic!("the complete response is kept"),
            _ => {}
        }
    }
    assert!(received == body && ended && closed);
}

fn goaway(last_stream: u32) -> Input {
    Input::Frame {
        stream: 0,
        message: Message::Goaway {
            last_stream,
            error: ErrorCode::NoError,
        },
    }
}

#[test]
fn error_goaway_names_the_last_peer_stream_and_then_closes() {
    let mut m = Http2::<4>::new(Role::Server, 3, 10);
    peer(&mut m, headers(1, false));
    peer(&mut m, headers(3, false));
    let high = m.remote_high;
    peer(&mut m, reset(7));
    let mut goaways = 0;
    let mut close_after_goaway = false;
    while let Some(w) = wire(&mut m) {
        match w {
            Wire::Frame {
                stream: 0,
                message: Message::Goaway { last_stream, error },
            } => {
                assert!(last_stream == high && error == ErrorCode::ProtocolError);
                goaways += 1;
            }
            Wire::Close => close_after_goaway = goaways == 1,
            _ => {}
        }
    }
    assert!(goaways == 1 && close_after_goaway);
}

#[test]
fn graceful_shutdown_ignores_later_peer_streams_and_finishes_earlier_ones() {
    let mut m = Http2::<4>::new(Role::Server, 3, 10);
    peer(&mut m, headers(1, true));
    command(&mut m, Command::Shutdown);
    let Some(Wire::Frame {
        stream: 0,
        message: Message::Goaway { last_stream, error },
    }) = wire(&mut m)
    else {
        panic!("shutdown sends GOAWAY first");
    };
    assert!(last_stream == 1 && error == ErrorCode::NoError);
    peer(&mut m, headers(3, false));
    assert!(matches!(m.state(3), Ok(State::Idle)));
    let window = m.recv_window;
    peer(
        &mut m,
        Input::Frame {
            stream: 3,
            message: Message::Data {
                bytes: alloc::vec![1; 10],
                padding: 0,
                end_stream: false,
            },
        },
    );
    assert!(m.error.is_none() && m.recv_window < window);
    command(&mut m, Command::Open { end_stream: false });
    while let Some(e) = event(&mut m) {
        assert!(!matches!(
            e,
            Event::Request { stream: 3 } | Event::Opened { .. }
        ));
    }
    command(
        &mut m,
        Command::Answer {
            stream: 1,
            end_stream: true,
        },
    );
    let mut closed = false;
    loop {
        let w = wire(&mut m);
        while event(&mut m).is_some() {}
        match w {
            Some(Wire::Close) => closed = true,
            Some(_) => {}
            None => break,
        }
    }
    assert!(closed && matches!(m.state(1), Ok(State::Closed)));
}

#[test]
fn received_goaway_refuses_streams_above_the_last_and_stops_new_ones() {
    let mut m = Http2::<4>::new(Role::Client, 3, 10);
    let a = client(&mut m);
    let b = client(&mut m);
    peer(&mut m, goaway(a));
    let mut told = false;
    let mut refused = false;
    while let Some(e) = event(&mut m) {
        match e {
            Event::Goaway { last_stream, .. } => told = last_stream == a,
            Event::Reset { stream, error } => {
                refused = stream == b && error == ErrorCode::RefusedStream
            }
            _ => {}
        }
    }
    assert!(told && refused);
    assert!(matches!(m.state(a), Ok(State::Open)));
    while let Some(w) = wire(&mut m) {
        assert!(!matches!(
            w,
            Wire::Frame {
                message: Message::Reset { .. },
                ..
            }
        ));
    }
    let high = m.local_high;
    command(&mut m, Command::Open { end_stream: false });
    assert!(m.local_high == high);
    peer(&mut m, goaway(b));
    assert!(m.received_goaway == Some(a));
}

fn ping(data: [u8; 8]) -> Input {
    Input::Frame {
        stream: 0,
        message: Message::Ping { data },
    }
}

#[test]
fn every_ping_is_answered_with_its_own_data_before_other_frames() {
    let mut m = Http2::<3>::new(Role::Client, 2, 10);
    let id = client(&mut m);
    let amount = credit(&mut m, id);
    command(
        &mut m,
        Command::Write {
            stream: id,
            bytes: alloc::vec![1; amount as usize],
        },
    );
    let first = [1, 2, 3, 4, 5, 6, 7, 8];
    let second = [8, 7, 6, 5, 4, 3, 2, 1];
    peer(&mut m, ping(first));
    peer(&mut m, ping(second));
    let mut answered = Vec::new();
    while let Some(Wire::Frame {
        stream: 0,
        message: Message::PingAck { data },
    }) = wire(&mut m)
    {
        answered.push(data);
    }
    assert!(answered.len() == 2 && answered.contains(&first) && answered.contains(&second));
}

#[test]
fn a_ping_ack_matches_an_outstanding_ping_once() {
    let mut m = Http2::<2>::new(Role::Client, 1, 10);
    let data = [9; 8];
    command(&mut m, Command::Ping { data });
    assert!(matches!(
        wire(&mut m),
        Some(Wire::Frame {
            stream: 0,
            message: Message::Ping { data: sent }
        }) if sent == data
    ));
    let ack = Input::Frame {
        stream: 0,
        message: Message::PingAck { data },
    };
    let stranger = Input::Frame {
        stream: 0,
        message: Message::PingAck { data: [0; 8] },
    };
    peer(&mut m, stranger);
    assert!(event(&mut m).is_none());
    peer(&mut m, ack);
    assert!(matches!(event(&mut m), Some(Event::PingAck { data: got }) if got == data));
    peer(
        &mut m,
        Input::Frame {
            stream: 0,
            message: Message::PingAck { data },
        },
    );
    assert!(event(&mut m).is_none() && m.error.is_none());
}

#[test]
fn ping_on_a_stream_is_a_connection_error() {
    let mut m = Http2::<2>::new(Role::Server, 1, 10);
    peer(&mut m, headers(1, false));
    peer(
        &mut m,
        Input::Frame {
            stream: 1,
            message: Message::Ping { data: [0; 8] },
        },
    );
    assert!(matches!(m.error, Some(ErrorCode::ProtocolError)));
}
