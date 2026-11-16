use super::*;
use fictionet_core::FromIter;

fn peer<const N: usize>(m: &mut Http2<N>, input: Input) {
    SM::<Input>::step(m, Time(1), &mut FromIter(core::iter::once(input)));
}

fn command<const N: usize>(m: &mut Http2<N>, input: Command) {
    SM::<Command>::step(m, Time(1), &mut FromIter(core::iter::once(input)));
}

fn limited(limit: u32) -> Settings {
    Settings {
        max_concurrent_streams: Some(limit),
        ..Settings::DEFAULT
    }
}

/// The peer acknowledges the SETTINGS we send next.
fn acknowledged<const N: usize>(m: &mut Http2<N>, settings: Settings) {
    assert!(matches!(
        wire(m),
        Some(Wire::Frame {
            stream: 0,
            message: Message::Settings(_)
        })
    ));
    peer(
        m,
        Input::Frame {
            stream: 0,
            message: Message::SettingsAck,
        },
    );
    if N != 0 {
        assert!(m.local == settings);
        assert!(matches!(event(m), Some(Event::Settings { local, .. }) if local == settings));
    }
}

/// A connection whose own concurrency limit is in effect.
fn machine<const N: usize>(role: Role, limit: u32, timeout: u64) -> Http2<N> {
    let mut m = Http2::<N>::new(role, limited(limit), timeout);
    acknowledged(&mut m, limited(limit));
    m
}

fn limit<const N: usize>(m: &mut Http2<N>, limit: u32) {
    command(m, Command::Settings(limited(limit)));
    acknowledged(m, limited(limit));
}

/// The peer sends one setting; we apply it and acknowledge.
fn peer_settings<const N: usize>(m: &mut Http2<N>, setting: Setting) {
    peer(
        m,
        Input::Frame {
            stream: 0,
            message: Message::Settings(alloc::vec![setting]),
        },
    );
    assert!(matches!(
        wire(m),
        Some(Wire::Frame {
            stream: 0,
            message: Message::SettingsAck
        })
    ));
    assert!(matches!(event(m), Some(Event::Settings { .. })));
}

fn headers(stream: u32, end_stream: bool) -> Input {
    Input::Frame {
        stream,
        message: Message::Headers {
            end_stream,
            priority: None,
            fields: Fields::End,
        },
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
        let mut m = machine::<4>(Role::Client, 3, 10);
        peer_settings(&mut m, Setting::MaxConcurrentStreams(limit));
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
    let mut m = machine::<2>(Role::Client, 1, 10);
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
    let mut m = machine::<3>(Role::Client, 2, 10);
    peer_settings(&mut m, Setting::MaxConcurrentStreams(1));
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
    let mut m = machine::<4>(Role::Server, 3, 10);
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
    peer_settings(&mut m, Setting::MaxConcurrentStreams(0));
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
    peer_settings(&mut m, Setting::MaxConcurrentStreams(1));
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
    let mut m = machine::<2>(Role::Server, 0, 10);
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
    while wire(&mut m).is_some() {}
    limit(&mut m, 2);
    for id in [1, 3, 5] {
        peer(&mut m, headers(id, false));
        assert!(matches!(m.state(id), Ok(State::Closed)));
    }
}

#[test]
fn spare_refusal_row_preserves_live_stream_progress() {
    let mut m = machine::<3>(Role::Server, u32::MAX, 10);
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
    let mut m = machine::<4>(Role::Client, 3, 10);
    let id = client(&mut m);
    let state = m.state(id);
    peer_settings(&mut m, Setting::MaxConcurrentStreams(0));
    assert!(m.state(id) == state);
    let high = m.local_high;
    command(&mut m, Command::Open { end_stream: false });
    assert!(m.local_high == high);
}

#[test]
fn invalid_identifiers_and_idle_resets_close_without_allocating_rows() {
    for id in [0, 1, 2, 0x8000_0000, u32::MAX] {
        let mut m = machine::<2>(Role::Server, 2, 10);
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
    let mut m = machine::<1>(Role::Server, 0, 10);
    for id in [1, 2, 0x7fff_ffff] {
        peer(
            &mut m,
            Input::Frame {
                stream: id,
                message: Message::Priority(Priority {
                    depends: 0,
                    exclusive: false,
                    weight: 16,
                }),
            },
        );
        assert!(m.vacancy().1 == m.slots.len());
        assert!(event(&mut m).is_none() && wire(&mut m).is_none());
    }
    let mut empty = machine::<0>(Role::Server, 0, 10);
    let mut source = FromIter(core::iter::once(headers(1, false)));
    SM::<Input>::step(&mut empty, Time(0), &mut source);
    assert!(source.next().is_some());
}

#[test]
fn question_has_one_answer_and_a_deadline_even_if_never_pulled() {
    let mut m = machine::<4>(Role::Server, 3, 5);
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
    let mut m = machine::<4>(Role::Client, 3, 10);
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
    let mut m = machine::<4>(Role::Client, 3, 10);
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
    let mut m = machine::<4>(Role::Client, 3, 10);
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
    let mut m = machine::<3>(Role::Client, 2, 10);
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
    peer_settings(&mut m, Setting::InitialWindowSize(0));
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
        let mut m = machine::<3>(Role::Client, 2, 10);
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
        let mut n = machine::<1>(Role::Server, 1, 10);
        peer(
            &mut n,
            Input::Frame {
                stream: 0,
                message: Message::WindowUpdate { more: amount },
            },
        );
        assert!(n.error.is_some());
    }
    let mut m = machine::<3>(Role::Client, 2, 10);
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
        let mut m = machine::<3>(role, 2, 10);
        for stream in [0, 1, MAX_WINDOW, u32::MAX] {
            command(&mut m, Command::Promise { stream });
            assert!(m.vacancy().1 == m.slots.len());
            assert!(event(&mut m).is_none() && wire(&mut m).is_none());
        }
    }
    for drain_peer_first in [false, true] {
        let mut m = machine::<3>(Role::Client, 2, 10);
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
        let mut m = machine::<4>(Role::Client, 3, 10);
        let parent = client(&mut m);
        peer(
            &mut m,
            Input::Frame {
                stream: parent,
                message: Message::PushPromise {
                    promised: 2,
                    fields: Fields::End,
                },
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
    let mut m = machine::<3>(Role::Client, 2, 10);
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
    let mut m = machine::<4>(Role::Server, 3, 10);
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

/// The kinds of frames written until the machine has nothing more.
fn written<const N: usize>(m: &mut Http2<N>) -> Vec<(bool, bool, bool)> {
    let mut kinds = Vec::new();
    while let Some(w) = wire(m) {
        kinds.push((
            matches!(
                w,
                Wire::Frame {
                    message: Message::Settings(_),
                    ..
                }
            ),
            matches!(
                w,
                Wire::Frame {
                    message: Message::Goaway { .. },
                    ..
                }
            ),
            matches!(w, Wire::Close),
        ));
    }
    kinds
}

#[test]
fn the_preface_settings_go_first_even_before_an_early_goaway() {
    let mut shut = Http2::<4>::new(Role::Server, Settings::DEFAULT, 10);
    command(&mut shut, Command::Shutdown);
    let kinds = written(&mut shut);
    assert!(kinds.first().is_some_and(|k| k.0));
    assert!(kinds.iter().any(|k| k.1));

    let mut failed = Http2::<4>::new(Role::Server, Settings::DEFAULT, 10);
    peer(
        &mut failed,
        Input::Frame {
            stream: 0,
            message: Message::Data {
                bytes: Vec::new(),
                padding: 0,
                end_stream: false,
            },
        },
    );
    let kinds = written(&mut failed);
    let goaway = kinds.iter().position(|k| k.1);
    let close = kinds.iter().position(|k| k.2);
    assert!(kinds.first().is_some_and(|k| k.0));
    assert!(goaway.is_some() && close.is_some() && goaway < close);
}

#[test]
fn nothing_is_written_after_the_transport_close() {
    let mut m = machine::<4>(Role::Server, 3, 10);
    peer(&mut m, goaway(0));
    assert!(written(&mut m).last().is_some_and(|k| k.2));
    command(&mut m, Command::Shutdown);
    command(&mut m, Command::Ping { data: [1; 8] });
    command(&mut m, Command::Settings(limited(1)));
    assert!(wire(&mut m).is_none());
}

#[test]
fn graceful_shutdown_ignores_later_peer_streams_and_finishes_earlier_ones() {
    let mut m = machine::<4>(Role::Server, 3, 10);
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
    let mut m = machine::<4>(Role::Client, 3, 10);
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
    let mut m = machine::<3>(Role::Client, 2, 10);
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
    let mut m = machine::<2>(Role::Client, 1, 10);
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
fn a_ping_flood_waits_for_the_wire_and_every_ping_is_answered() {
    let mut m = machine::<2>(Role::Server, 1, 10);
    let flood = 3 * PINGS;
    let mut inputs = FromIter((0..flood).map(|i| ping([i as u8; 8])));
    let mut answered = Vec::new();
    let mut rounds = 0;
    while answered.len() < flood && rounds <= flood {
        SM::<Input>::step(&mut m, Time(1), &mut inputs);
        assert!(m.answers.len <= PINGS);
        while let Some(w) = wire(&mut m) {
            if let Wire::Frame {
                message: Message::PingAck { data },
                ..
            } = w
            {
                answered.push(data);
            }
        }
        rounds += 1;
    }
    assert!(rounds > 1 && m.error.is_none());
    assert!(answered.len() == flood);
    assert!((0..flood).all(|i| answered.contains(&[i as u8; 8])));
}

#[test]
fn our_oldest_unanswered_ping_is_forgotten_when_the_queue_is_full() {
    let mut m = machine::<2>(Role::Client, 1, 10);
    let mut i = 0u8;
    while usize::from(i) <= PINGS {
        command(&mut m, Command::Ping { data: [i; 8] });
        while wire(&mut m).is_some() {}
        i += 1;
    }
    assert!(m.pings.len <= PINGS);
    let ack = |data| Input::Frame {
        stream: 0,
        message: Message::PingAck { data },
    };
    peer(&mut m, ack([0; 8]));
    assert!(event(&mut m).is_none());
    peer(&mut m, ack([i - 1; 8]));
    assert!(matches!(event(&mut m), Some(Event::PingAck { data }) if data == [i - 1; 8]));

    let mut n = machine::<2>(Role::Client, 1, 10);
    let mut pings = FromIter((0..2 * PINGS).map(|i| Command::Ping { data: [i as u8; 8] }));
    SM::<Command>::step(&mut n, Time(1), &mut pings);
    let mut written = 0;
    while let Some(w) = wire(&mut n) {
        written += usize::from(matches!(
            w,
            Wire::Frame {
                message: Message::Ping { .. },
                ..
            }
        ));
    }
    assert!(written == PINGS);
    SM::<Command>::step(&mut n, Time(1), &mut pings);
    assert!(wire(&mut n).is_some());
}

#[test]
fn ping_on_a_stream_is_a_connection_error() {
    let mut m = machine::<2>(Role::Server, 1, 10);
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

fn settings_frame(entries: Vec<Setting>) -> Input {
    Input::Frame {
        stream: 0,
        message: Message::Settings(entries),
    }
}

fn acks<const N: usize>(m: &mut Http2<N>) -> usize {
    let mut count = 0;
    while let Some(w) = wire(m) {
        if matches!(
            w,
            Wire::Frame {
                message: Message::SettingsAck,
                ..
            }
        ) {
            count += 1;
        }
    }
    count
}

#[test]
fn invalid_setting_values_are_connection_errors_with_their_codes_and_get_no_ack() {
    let cases = [
        (
            Role::Server,
            Setting::EnablePush(2),
            ErrorCode::ProtocolError,
        ),
        (
            Role::Client,
            Setting::EnablePush(1),
            ErrorCode::ProtocolError,
        ),
        (
            Role::Server,
            Setting::InitialWindowSize(MAX_WINDOW + 1),
            ErrorCode::FlowControlError,
        ),
        (
            Role::Server,
            Setting::MaxFrameSize(MIN_FRAME - 1),
            ErrorCode::ProtocolError,
        ),
        (
            Role::Server,
            Setting::MaxFrameSize(MAX_FRAME + 1),
            ErrorCode::ProtocolError,
        ),
    ];
    for (role, setting, code) in cases {
        let mut m = machine::<2>(role, 1, 10);
        peer(&mut m, settings_frame(alloc::vec![setting]));
        assert!(m.error == Some(code));
        assert!(acks(&mut m) == 0);
    }
}

#[test]
fn unknown_settings_are_ignored_and_each_frame_gets_one_ack() {
    let mut m = machine::<2>(Role::Server, 1, 10);
    peer(
        &mut m,
        settings_frame(alloc::vec![
            Setting::Unknown { id: 0x99, value: 7 },
            Setting::Unknown { id: 0x9a, value: 0 },
        ]),
    );
    assert!(m.error.is_none() && m.peer == Settings::DEFAULT);
    assert!(acks(&mut m) == 1);
    peer(
        &mut m,
        settings_frame(alloc::vec![
            Setting::HeaderTableSize(0),
            Setting::MaxHeaderListSize(100),
        ]),
    );
    assert!(m.peer.header_table_size == 0 && m.peer.max_header_list_size == Some(100));
    assert!(acks(&mut m) == 1);
    peer(
        &mut m,
        Input::Frame {
            stream: 0,
            message: Message::SettingsAck,
        },
    );
    assert!(m.error.is_none() && m.local == limited(1));
}

#[test]
fn settings_on_a_stream_are_a_connection_error() {
    let mut m = machine::<2>(Role::Server, 1, 10);
    peer(&mut m, headers(1, false));
    peer(
        &mut m,
        Input::Frame {
            stream: 1,
            message: Message::Settings(Vec::new()),
        },
    );
    assert!(matches!(m.error, Some(ErrorCode::ProtocolError)));
}

#[test]
fn our_settings_take_effect_only_when_acknowledged() {
    let mut m = machine::<4>(Role::Server, 3, 10);
    command(&mut m, Command::Settings(limited(0)));
    peer(&mut m, headers(1, false));
    assert!(matches!(m.state(1), Ok(State::Open)));
    acknowledged(&mut m, limited(0));
    peer(&mut m, headers(3, false));
    assert!(matches!(m.state(3), Ok(State::Refused)));
}

fn settings_written<const N: usize>(m: &mut Http2<N>) -> usize {
    let mut count = 0;
    while let Some(w) = wire(m) {
        count += usize::from(matches!(
            w,
            Wire::Frame {
                message: Message::Settings(_),
                ..
            }
        ));
    }
    count
}

#[test]
fn unacknowledged_settings_are_bounded_and_the_newest_values_still_apply() {
    let mut m = machine::<4>(Role::Server, 3, 10);
    let last = UNACKED as u32 + 2;
    for limit in 1..=last {
        command(&mut m, Command::Settings(limited(limit)));
    }
    assert!(settings_written(&mut m) == UNACKED);
    let ack = || Input::Frame {
        stream: 0,
        message: Message::SettingsAck,
    };
    peer(&mut m, ack());
    assert!(m.local == limited(1));
    assert!(settings_written(&mut m) == 1);
    for _ in 0..UNACKED {
        peer(&mut m, ack());
    }
    assert!(m.local == limited(last));
    peer(&mut m, ack());
    assert!(m.local == limited(last) && m.error.is_none());
}

#[test]
fn lowering_our_initial_window_lowers_open_stream_receive_windows() {
    let mut m = machine::<3>(Role::Client, 2, 10);
    let id = client(&mut m);
    peer(&mut m, headers(id, false));
    command(
        &mut m,
        Command::Settings(Settings {
            initial_window_size: 10,
            ..limited(2)
        }),
    );
    acknowledged(
        &mut m,
        Settings {
            initial_window_size: 10,
            ..limited(2)
        },
    );
    peer(
        &mut m,
        Input::Frame {
            stream: id,
            message: Message::Data {
                bytes: alloc::vec![0; 11],
                padding: 0,
                end_stream: false,
            },
        },
    );
    assert!(m.error.is_none());
    assert!(matches!(m.state(id), Ok(State::Closed)));
}

#[test]
fn peer_settings_apply_before_the_ack_and_bound_outgoing_frames() {
    let mut m = machine::<3>(Role::Client, 2, 10);
    let id = client(&mut m);
    peer(
        &mut m,
        settings_frame(alloc::vec![
            Setting::MaxConcurrentStreams(0),
            Setting::MaxFrameSize(20_000),
        ]),
    );
    assert!(acks(&mut m) == 1);
    let high = m.local_high;
    command(&mut m, Command::Open { end_stream: false });
    assert!(m.local_high == high);
    let amount = credit(&mut m, id);
    command(
        &mut m,
        Command::Write {
            stream: id,
            bytes: alloc::vec![3; amount as usize],
        },
    );
    let mut largest = 0;
    while let Some(w) = wire(&mut m) {
        if let Wire::Frame {
            message: Message::Data { bytes, .. },
            ..
        } = w
        {
            largest = largest.max(bytes.len());
        }
    }
    assert!(largest > MIN_FRAME as usize && largest <= 20_000);
}

#[test]
fn a_server_never_pushes_when_the_client_disabled_push() {
    let mut m = machine::<4>(Role::Server, 3, 10);
    peer(&mut m, settings_frame(alloc::vec![Setting::EnablePush(0)]));
    assert!(acks(&mut m) == 1);
    peer(&mut m, headers(1, false));
    let high = m.local_high;
    command(&mut m, Command::Promise { stream: 1 });
    assert!(m.local_high == high);
}

#[test]
fn a_push_promise_after_push_was_disabled_and_acknowledged_is_a_connection_error() {
    let mut m = Http2::<4>::new(
        Role::Client,
        Settings {
            enable_push: false,
            ..Settings::DEFAULT
        },
        10,
    );
    let parent_before_ack = client_after_preface(&mut m);
    peer(
        &mut m,
        Input::Frame {
            stream: parent_before_ack,
            message: Message::PushPromise {
                promised: 2,
                fields: Fields::End,
            },
        },
    );
    assert!(m.error.is_none());
    peer(
        &mut m,
        Input::Frame {
            stream: 0,
            message: Message::SettingsAck,
        },
    );
    peer(
        &mut m,
        Input::Frame {
            stream: parent_before_ack,
            message: Message::PushPromise {
                promised: 4,
                fields: Fields::End,
            },
        },
    );
    assert!(matches!(m.error, Some(ErrorCode::ProtocolError)));
}

fn client_after_preface<const N: usize>(m: &mut Http2<N>) -> u32 {
    assert!(matches!(
        wire(m),
        Some(Wire::Frame {
            message: Message::Settings(_),
            ..
        })
    ));
    client(m)
}

fn opening(stream: u32) -> Input {
    Input::Frame {
        stream,
        message: Message::Headers {
            end_stream: false,
            priority: None,
            fields: Fields::More,
        },
    }
}

fn continuation(stream: u32, fields: Fields) -> Input {
    Input::Frame {
        stream,
        message: Message::Continuation { fields },
    }
}

#[test]
fn a_field_block_takes_effect_once_its_last_continuation_arrives() {
    let mut m = machine::<3>(Role::Server, 2, 10);
    peer(&mut m, opening(1));
    peer(&mut m, continuation(1, Fields::More));
    assert!(matches!(m.state(1), Ok(State::Idle)) && event(&mut m).is_none());
    peer(&mut m, continuation(1, Fields::End));
    assert!(m.error.is_none());
    assert!(matches!(event(&mut m), Some(Event::Request { stream: 1 })));
    assert!(matches!(m.state(1), Ok(State::Open)));
}

#[test]
fn anything_but_continuation_on_the_same_stream_inside_a_block_is_a_connection_error() {
    let interlopers = [
        Input::Frame {
            stream: 1,
            message: Message::Data {
                bytes: alloc::vec![1],
                padding: 0,
                end_stream: false,
            },
        },
        continuation(3, Fields::End),
        ping([0; 8]),
        headers(3, false),
    ];
    for interloper in interlopers {
        let mut m = machine::<3>(Role::Server, 2, 10);
        peer(&mut m, opening(1));
        peer(&mut m, interloper);
        assert!(matches!(m.error, Some(ErrorCode::ProtocolError)));
    }
}

#[test]
fn a_continuation_without_an_open_block_is_a_connection_error() {
    let mut m = machine::<3>(Role::Server, 2, 10);
    peer(&mut m, headers(1, false));
    peer(&mut m, continuation(1, Fields::End));
    assert!(matches!(m.error, Some(ErrorCode::ProtocolError)));
}

#[test]
fn a_push_promise_block_reserves_its_stream_when_complete() {
    let mut m = machine::<4>(Role::Client, 3, 10);
    let parent = client(&mut m);
    peer(
        &mut m,
        Input::Frame {
            stream: parent,
            message: Message::PushPromise {
                promised: 2,
                fields: Fields::More,
            },
        },
    );
    assert!(matches!(m.state(2), Ok(State::Idle)));
    peer(&mut m, continuation(parent, Fields::End));
    assert!(matches!(m.state(2), Ok(State::ReservedRemote)));
}

fn priority(stream: u32, depends: u32) -> Input {
    Input::Frame {
        stream,
        message: Message::Priority(Priority {
            depends,
            exclusive: true,
            weight: 200,
        }),
    }
}

#[test]
fn priority_signals_change_nothing_unless_a_stream_depends_on_itself() {
    let mut m = machine::<3>(Role::Server, 2, 10);
    peer(&mut m, headers(1, false));
    let state = m.state(1);
    peer(&mut m, priority(1, 3));
    peer(&mut m, priority(5, 1));
    assert!(m.error.is_none() && m.state(1) == state);
    assert!(matches!(m.state(5), Ok(State::Idle)));
    peer(&mut m, priority(1, 1));
    assert!(m.error.is_none());
    assert!(matches!(m.state(1), Ok(State::Closed)));
    let mut reset = false;
    while let Some(w) = wire(&mut m) {
        if let Wire::Frame {
            stream: 1,
            message: Message::Reset { error },
        } = w
        {
            reset = error == ErrorCode::ProtocolError;
        }
    }
    assert!(reset);
}

#[test]
fn a_stream_opening_with_itself_as_dependency_is_a_connection_error() {
    let mut m = machine::<3>(Role::Server, 2, 10);
    peer(
        &mut m,
        Input::Frame {
            stream: 1,
            message: Message::Headers {
                end_stream: false,
                priority: Some(Priority {
                    depends: 1,
                    exclusive: false,
                    weight: 16,
                }),
                fields: Fields::End,
            },
        },
    );
    assert!(matches!(m.error, Some(ErrorCode::ProtocolError)));
    let mut n = machine::<3>(Role::Server, 2, 10);
    peer(&mut n, priority(7, 7));
    assert!(matches!(n.error, Some(ErrorCode::ProtocolError)));
}

#[test]
fn a_split_self_dependent_block_on_a_live_stream_is_only_a_stream_error() {
    let mut m = machine::<3>(Role::Server, 2, 10);
    peer(&mut m, headers(1, false));
    peer(
        &mut m,
        Input::Frame {
            stream: 1,
            message: Message::Headers {
                end_stream: true,
                priority: Some(Priority {
                    depends: 1,
                    exclusive: false,
                    weight: 16,
                }),
                fields: Fields::More,
            },
        },
    );
    peer(&mut m, continuation(1, Fields::More));
    peer(&mut m, continuation(1, Fields::End));
    assert!(m.error.is_none());
    assert!(matches!(m.state(1), Ok(State::Closed)));
    assert!(reset_sent(&mut m, 1));
}

fn head(stream: u32, end_stream: bool, fields: Fields) -> Input {
    Input::Frame {
        stream,
        message: Message::Headers {
            end_stream,
            priority: None,
            fields,
        },
    }
}

fn reset_sent<const N: usize>(m: &mut Http2<N>, id: u32) -> bool {
    let mut sent = false;
    while let Some(w) = wire(m) {
        if let Wire::Frame {
            stream,
            message: Message::Reset { error },
        } = w
        {
            sent |= stream == id && error == ErrorCode::ProtocolError;
        }
    }
    sent
}

#[test]
fn informational_heads_come_as_their_own_events_before_the_response() {
    let mut m = machine::<3>(Role::Client, 2, 10);
    let id = client(&mut m);
    peer(&mut m, head(id, false, Fields::Informational(100)));
    assert!(
        matches!(event(&mut m), Some(Event::Informational { stream, status: 100 }) if stream == id)
    );
    peer(&mut m, head(id, false, Fields::More));
    peer(&mut m, continuation(id, Fields::Informational(103)));
    peer(&mut m, headers(id, false));
    let mut seen = Vec::new();
    while let Some(e) = event(&mut m) {
        match e {
            Event::Informational { status, .. } => seen.push(status),
            Event::Response { .. } => seen.push(200),
            _ => {}
        }
    }
    assert!(seen == alloc::vec![103, 200]);
    assert!(matches!(m.state(id), Ok(State::Open)));
}

#[test]
fn malformed_informational_heads_reset_their_stream() {
    let cases = [
        (Fields::Informational(101), false, false),
        (Fields::Informational(103), true, false),
        (Fields::Informational(200), false, false),
        (Fields::Informational(103), false, true),
        (Fields::End, false, true),
    ];
    for (fields, end_stream, after_final) in cases {
        let mut m = machine::<3>(Role::Client, 2, 10);
        let id = client(&mut m);
        if after_final {
            peer(&mut m, headers(id, false));
        }
        peer(&mut m, head(id, end_stream, fields));
        assert!(m.error.is_none());
        assert!(matches!(m.state(id), Ok(State::Closed)));
        while let Some(e) = event(&mut m) {
            assert!(!matches!(e, Event::Informational { .. }));
        }
        assert!(reset_sent(&mut m, id));
    }
}

#[test]
fn a_request_carrying_an_informational_status_is_an_error() {
    let mut m = machine::<3>(Role::Server, 2, 10);
    peer(&mut m, head(1, false, Fields::Informational(103)));
    assert!(matches!(m.error, Some(ErrorCode::ProtocolError)));
}
