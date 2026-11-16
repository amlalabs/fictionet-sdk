use super::*;
use alloc::{vec, vec::Vec};
use fictionet_core::FromIter;

fn settings(server: bool, maximum: u64) -> Settings {
    Settings {
        server,
        send_capacity: 16,
        receive_capacity: 16,
        peer_max_data: maximum,
        peer_bidi_local: 64,
        peer_bidi_remote: 64,
        peer_uni: 64,
        peer_streams_bidi: 8,
        peer_streams_uni: 8,
        receive_max_data: maximum,
        receive_streams_bidi: 8,
        receive_streams_uni: 8,
    }
}

fn command(engine: &mut Streams<Vec<u8>>, value: Command<Vec<u8>>) {
    engine.step(Time(0), &mut FromIter(core::iter::once(value)));
}

fn input(engine: &mut Streams<Vec<u8>>, value: Input<Vec<u8>>) {
    engine.step(Time(0), &mut FromIter(core::iter::once(value)));
}

fn event(engine: &mut Streams<Vec<u8>>) -> Option<Event<Vec<u8>>> {
    engine.next()
}
fn frame(engine: &mut Streams<Vec<u8>>) -> Option<Frame<Vec<u8>>> {
    engine.next()
}

fn offer_credit(engine: &mut Streams<Vec<u8>>, total: &mut u64) {
    while let Some(event) = event(engine) {
        if let Event::Writable { stream, more } = event {
            *total = total.saturating_add(more as u64);
            command(
                engine,
                Command::Write {
                    stream,
                    bytes: Piece::new(vec![37; more]),
                },
            );
        }
    }
}

fn send_all(engine: &mut Streams<Vec<u8>>, bounds: &mut [u64; 2]) -> Result<u64, Error> {
    let mut sent = 0u64;
    let mut running = true;
    while running {
        input(engine, Input::Buffer(vec![0; 7]));
        match frame(engine) {
            Some(Frame::Stream {
                stream,
                offset,
                length,
                ..
            }) => {
                let end = offset.checked_add(length as u64).ok_or(Error::Encoding)?;
                let bound = bounds
                    .get_mut((stream / 4) as usize)
                    .ok_or(Error::StreamState)?;
                sent = sent.saturating_add(end.saturating_sub(*bound));
                *bound = (*bound).max(end);
            }
            Some(_) => {}
            None => running = false,
        }
    }
    Ok(sent)
}

#[test]
fn every_grant_and_transmission_respects_both_peer_limits() -> Result<(), Error> {
    for stream_limit in [0, 1, 7, 15, 16, 17, MAX] {
        for maximum in 0..40 {
            let mut limits = settings(false, maximum);
            limits.peer_bidi_remote = stream_limit;
            let mut engine = Streams::new(limits)?;
            for _ in 0..2 {
                command(
                    &mut engine,
                    Command::Open {
                        unidirectional: false,
                    },
                );
            }
            let mut granted = 0;
            offer_credit(&mut engine, &mut granted);
            assert!(granted <= maximum);
            let mut ends = [0; 2];
            let sent = send_all(&mut engine, &mut ends)?;
            assert!(sent <= maximum);
            assert!(
                ends.iter()
                    .all(|end| *end <= engine.settings.peer_bidi_remote)
            );
            assert!(engine.claimed <= engine.settings.peer_max_data);
            for slot in &engine.slots {
                assert!(slot.written.saturating_add(slot.credit) <= slot.peer_limit);
            }
        }
    }
    Ok(())
}

#[test]
fn removing_the_connection_limit_breaks_the_shared_budget() -> Result<(), Error> {
    let peer_budget = 17;
    let mut bounded = Streams::new(settings(false, peer_budget))?;
    let mut control = Streams::new(settings(false, MAX))?;
    for engine in [&mut bounded, &mut control] {
        for _ in 0..2 {
            command(
                engine,
                Command::Open {
                    unidirectional: false,
                },
            );
        }
        let mut granted = 0;
        offer_credit(engine, &mut granted);
    }
    assert!(send_all(&mut bounded, &mut [0; 2])? <= peer_budget);
    assert!(send_all(&mut control, &mut [0; 2])? > peer_budget);
    Ok(())
}

#[test]
fn reordering_duplication_and_loss_preserve_ordered_bytes() -> Result<(), Error> {
    let original: Vec<u8> = (0..16).collect();
    let mut sender = Streams::new(settings(false, 64))?;
    let mut receiver = Streams::new(settings(true, 64))?;
    command(
        &mut sender,
        Command::Open {
            unidirectional: true,
        },
    );
    let mut id = None;
    while let Some(next) = event(&mut sender) {
        if let Event::Writable { stream, more } = next {
            assert!(original.len() <= more);
            id = Some(stream);
            command(
                &mut sender,
                Command::Write {
                    stream,
                    bytes: Piece::new(original.clone()),
                },
            );
            command(&mut sender, Command::Finish { stream });
        }
    }
    let stream = id.ok_or(Error::StreamState)?;
    let mut pieces = Vec::new();
    let mut running = true;
    while running {
        input(&mut sender, Input::Buffer(vec![0; 5]));
        match frame(&mut sender) {
            Some(value) => pieces.push(value),
            None => running = false,
        }
    }
    let lost = pieces.pop().ok_or(Error::StreamState)?;
    input(&mut sender, Input::Lost(lost));
    input(&mut sender, Input::Buffer(vec![0; 16]));
    pieces.push(frame(&mut sender).ok_or(Error::StreamState)?);
    for value in pieces.into_iter().rev() {
        if let Frame::Stream {
            stream,
            offset,
            bytes,
            length,
            fin,
        } = value
        {
            for _ in 0..2 {
                input(
                    &mut receiver,
                    Input::Frame(Frame::Stream {
                        stream,
                        offset,
                        bytes: bytes.clone(),
                        length,
                        fin,
                    }),
                );
            }
            input(
                &mut sender,
                Input::Acknowledged(Frame::Stream {
                    stream,
                    offset,
                    bytes,
                    length,
                    fin,
                }),
            );
        }
    }
    command(&mut receiver, Command::Read { stream, more: 3 });
    let mut delivered = Vec::new();
    let mut ended = false;
    for _ in 0..20 {
        command(&mut receiver, Command::Buffer(vec![0; 4]));
        while let Some(next) = event(&mut receiver) {
            match next {
                Event::Data { bytes, length, .. } => {
                    delivered.extend_from_slice(bytes.get(..length).ok_or(Error::Capacity)?)
                }
                Event::End { .. } => ended = true,
                Event::ConnectionClosed { .. } => assert!(false, "valid reordering remains live"),
                _ => {}
            }
        }
        if !ended {
            command(&mut receiver, Command::Read { stream, more: 2 });
        }
    }
    assert!(ended);
    assert!(delivered.iter().eq(original.iter()));
    assert!(sender.slots.iter().all(|slot| send_terminal(slot.send)));
    Ok(())
}

#[test]
fn unread_stream_does_not_block_another_stream() -> Result<(), Error> {
    let mut engine = Streams::new(settings(true, 64))?;
    let original = vec![1, 3, 5, 7];
    for stream in [0, 4] {
        input(
            &mut engine,
            Input::Frame(Frame::Stream {
                stream,
                offset: 0,
                bytes: Piece::new(original.clone()),
                length: original.len(),
                fin: true,
            }),
        );
    }
    command(
        &mut engine,
        Command::Read {
            stream: 4,
            more: original.len(),
        },
    );
    command(&mut engine, Command::Buffer(vec![0; 16]));
    let mut delivered = Vec::new();
    while let Some(next) = event(&mut engine) {
        if let Event::Data {
            stream,
            bytes,
            length,
        } = next
        {
            assert!(stream != 0);
            delivered.extend_from_slice(bytes.get(..length).ok_or(Error::Capacity)?);
        }
    }
    assert!(delivered.iter().eq(original.iter()));
    assert!(
        engine
            .slots
            .iter()
            .filter(|slot| slot.id == 0)
            .all(|slot| slot.read == 0)
    );
    Ok(())
}

#[test]
fn over_credit_resets_only_its_sending_half_and_refunds_unused_credit() -> Result<(), Error> {
    let mut engine = Streams::new(settings(false, 16))?;
    for _ in 0..2 {
        command(
            &mut engine,
            Command::Open {
                unidirectional: false,
            },
        );
    }
    let mut offender = None;
    while let Some(next) = event(&mut engine) {
        if let Event::Writable { stream, more } = next {
            offender = Some(stream);
            command(
                &mut engine,
                Command::Write {
                    stream,
                    bytes: Piece::new(vec![0; more.saturating_add(1)]),
                },
            );
            break;
        }
    }
    let offender = offender.ok_or(Error::StreamState)?;
    let mut other_progress = false;
    while let Some(next) = event(&mut engine) {
        if let Event::Writable { stream, more } = next {
            assert!(stream != offender);
            assert!(more > 0);
            other_progress = true;
        }
    }
    assert!(other_progress);
    assert!(!engine.closed);
    let before = engine.claimed;
    command(
        &mut engine,
        Command::Write {
            stream: offender,
            bytes: Piece::new(vec![1; 100]),
        },
    );
    assert!(engine.claimed == before);
    Ok(())
}

#[test]
fn highest_offsets_and_reset_final_sizes_consume_connection_credit() -> Result<(), Error> {
    for reset in [false, true] {
        let mut engine = Streams::new(settings(true, 15))?;
        input(
            &mut engine,
            Input::Frame(Frame::Stream {
                stream: 0,
                offset: 7,
                bytes: Piece::new(vec![8]),
                length: 1,
                fin: false,
            }),
        );
        let first = engine.receive_used;
        input(
            &mut engine,
            Input::Frame(Frame::Stream {
                stream: 0,
                offset: 7,
                bytes: Piece::new(vec![8]),
                length: 1,
                fin: false,
            }),
        );
        assert!(engine.receive_used == first);
        let violation = if reset {
            Frame::ResetStream {
                stream: 4,
                error: 0,
                final_size: 8,
            }
        } else {
            Frame::Stream {
                stream: 4,
                offset: 7,
                bytes: Piece::new(vec![8]),
                length: 1,
                fin: false,
            }
        };
        input(&mut engine, Input::Frame(violation));
        assert!(matches!(engine.error, Some(Error::FlowControl)));
    }
    Ok(())
}

#[test]
fn changed_final_size_and_wrong_direction_are_connection_errors() -> Result<(), Error> {
    for stream in [0, 3] {
        let mut engine = Streams::new(settings(true, 64))?;
        input(
            &mut engine,
            Input::Frame(Frame::Stream {
                stream,
                offset: 0,
                bytes: Piece::new(vec![1]),
                length: 1,
                fin: true,
            }),
        );
        if stream == 0 {
            assert!(!engine.closed);
            input(
                &mut engine,
                Input::Frame(Frame::ResetStream {
                    stream,
                    error: 0,
                    final_size: 2,
                }),
            );
            assert!(matches!(engine.error, Some(Error::FinalSize)));
        } else {
            assert!(matches!(engine.error, Some(Error::StreamState)));
        }
    }
    Ok(())
}

#[test]
fn stream_names_never_repeat_and_high_peer_names_open_lower_streams() -> Result<(), Error> {
    let mut engine = Streams::new(settings(true, 64))?;
    input(
        &mut engine,
        Input::Frame(Frame::Stream {
            stream: 12,
            offset: 0,
            bytes: Piece::new(Vec::new()),
            length: 0,
            fin: true,
        }),
    );
    let mut names = Vec::new();
    while let Some(next) = event(&mut engine) {
        if let Event::Opened { stream, local } = next {
            assert!(!local);
            names.push(stream);
        }
    }
    assert!(names.windows(2).all(|pair| match pair {
        [a, b] => a < b,
        _ => false,
    }));
    assert!(names.iter().copied().eq((0..=12).step_by(4)));
    for _ in 0..12 {
        command(
            &mut engine,
            Command::Open {
                unidirectional: true,
            },
        );
    }
    let mut last = None;
    while let Some(next) = event(&mut engine) {
        if let Event::Opened { stream, local } = next {
            assert!(local);
            if let Some(previous) = last {
                assert!(stream > previous);
            }
            last = Some(stream);
            assert!(stream / 4 < engine.settings.peer_streams_uni);
        }
    }
    Ok(())
}

#[test]
fn limits_only_increase_and_extreme_inputs_do_not_wrap() -> Result<(), Error> {
    let mut engine = Streams::new(settings(false, 32))?;
    input(&mut engine, Input::Frame(Frame::MaxData { maximum: 64 }));
    input(&mut engine, Input::Frame(Frame::MaxData { maximum: 0 }));
    assert!(engine.settings.peer_max_data >= 64);
    command(
        &mut engine,
        Command::Read {
            stream: u64::MAX,
            more: usize::MAX,
        },
    );
    assert!(!engine.closed);
    input(
        &mut engine,
        Input::Frame(Frame::MaxStreams {
            unidirectional: true,
            maximum: u64::MAX,
        }),
    );
    assert!(matches!(engine.error, Some(Error::Encoding)));
    let mut engine = Streams::new(settings(true, 32))?;
    input(
        &mut engine,
        Input::Frame(Frame::Stream {
            stream: 0,
            offset: u64::MAX,
            bytes: Piece::new(vec![0]),
            length: 1,
            fin: true,
        }),
    );
    assert!(matches!(engine.error, Some(Error::Encoding)));
    Ok(())
}

#[test]
fn acknowledged_storage_and_advertised_windows_support_long_streams() -> Result<(), Error> {
    let original: Vec<u8> = (0..100).collect();
    let mut local = settings(false, 16);
    local.peer_uni = 16;
    let mut sender = Streams::new(local)?;
    let mut receiver = Streams::new(settings(true, 16))?;
    command(
        &mut sender,
        Command::Open {
            unidirectional: true,
        },
    );
    let mut written = 0usize;
    let mut delivered = Vec::new();
    let mut ended = false;
    for _ in 0..100 {
        while let Some(next) = event(&mut sender) {
            if let Event::Writable { stream, more } = next {
                let end = written.saturating_add(more).min(original.len());
                let bytes = original.get(written..end).ok_or(Error::Capacity)?.to_vec();
                command(
                    &mut sender,
                    Command::Write {
                        stream,
                        bytes: Piece::new(bytes),
                    },
                );
                written = end;
                if written == original.len() {
                    command(&mut sender, Command::Finish { stream });
                }
            }
        }
        input(&mut sender, Input::Buffer(vec![0; 5]));
        if let Some(value) = frame(&mut sender) {
            if let Frame::Stream {
                stream,
                offset,
                bytes,
                length,
                fin,
            } = value
            {
                input(
                    &mut receiver,
                    Input::Frame(Frame::Stream {
                        stream,
                        offset,
                        bytes: bytes.clone(),
                        length,
                        fin,
                    }),
                );
                input(
                    &mut sender,
                    Input::Acknowledged(Frame::Stream {
                        stream,
                        offset,
                        bytes,
                        length,
                        fin,
                    }),
                );
                command(
                    &mut receiver,
                    Command::Read {
                        stream,
                        more: usize::MAX,
                    },
                );
            }
        }
        command(&mut receiver, Command::Buffer(vec![0; 7]));
        while let Some(next) = event(&mut receiver) {
            match next {
                Event::Data { bytes, length, .. } => {
                    delivered.extend_from_slice(bytes.get(..length).ok_or(Error::Capacity)?)
                }
                Event::End { .. } => ended = true,
                _ => {}
            }
        }
        while let Some(value) = frame(&mut receiver) {
            input(&mut sender, Input::Frame(value));
        }
        assert!(!sender.closed && !receiver.closed);
        assert!(sender.claimed <= sender.settings.peer_max_data);
        assert!(receiver.receive_used <= receiver.receive_limit);
    }
    assert!(ended);
    assert!(delivered.iter().eq(original.iter()));
    Ok(())
}

#[test]
fn reading_does_not_grant_wire_credit_until_the_limit_is_sent() -> Result<(), Error> {
    for advertise in [false, true] {
        let mut engine = Streams::new(settings(true, 16))?;
        input(
            &mut engine,
            Input::Frame(Frame::Stream {
                stream: 0,
                offset: 0,
                bytes: Piece::new(vec![1; 16]),
                length: 16,
                fin: false,
            }),
        );
        command(
            &mut engine,
            Command::Read {
                stream: 0,
                more: usize::MAX,
            },
        );
        command(&mut engine, Command::Buffer(vec![0; 16]));
        while event(&mut engine).is_some() {}
        if advertise {
            while frame(&mut engine).is_some() {}
        }
        input(
            &mut engine,
            Input::Frame(Frame::Stream {
                stream: 0,
                offset: 16,
                bytes: Piece::new(vec![2]),
                length: 1,
                fin: false,
            }),
        );
        assert!(engine.closed != advertise);
    }
    Ok(())
}

#[test]
fn stopping_a_completed_or_completing_stream_releases_its_storage() -> Result<(), Error> {
    for complete_first in [false, true] {
        let mut engine = Streams::new(settings(true, 16))?;
        input(
            &mut engine,
            Input::Frame(Frame::Stream {
                stream: 2,
                offset: 0,
                bytes: Piece::new(vec![1]),
                length: 1,
                fin: complete_first,
            }),
        );
        command(
            &mut engine,
            Command::Stop {
                stream: 2,
                error: 0,
            },
        );
        if !complete_first {
            input(
                &mut engine,
                Input::Frame(Frame::Stream {
                    stream: 2,
                    offset: 1,
                    bytes: Piece::new(vec![2]),
                    length: 1,
                    fin: true,
                }),
            );
        }
        assert!(!engine.closed);
        for slot in &engine.slots {
            assert!(receive_terminal(slot.receive));
            assert!(slot.rx.is_empty());
            assert!(slot.read == slot.high);
        }
        assert!(engine.receive_maximum > engine.receive_limit);
    }
    Ok(())
}
