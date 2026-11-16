use super::*;

fn machine(limit: usize) -> Result<Http3<Vec<u8>>, u64> {
    Http3::new(Settings {
        requests: limit,
        pending: limit,
        buffer: 4096,
        timeout: 100,
    })
}

fn below(h: &mut Http3<Vec<u8>>, event: QuicEvent<Vec<u8>>) {
    h.step(Time(0), &mut FromIter(core::iter::once(event)));
}

fn above(h: &mut Http3<Vec<u8>>, command: Command<Vec<u8>>) {
    h.step(Time(0), &mut FromIter(core::iter::once(command)));
}

fn resume(h: &mut Http3<Vec<u8>>) {
    h.step(
        Time(0),
        &mut FromIter(core::iter::empty::<Command<Vec<u8>>>()),
    );
}

fn drain(h: &mut Http3<Vec<u8>>) -> Vec<QuicCommand<Vec<u8>>> {
    let mut commands = Vec::new();
    while let Some(command) = Source::<QuicCommand<Vec<u8>>>::next(h) {
        commands.push(command);
    }
    commands
}

fn open(h: &mut Http3<Vec<u8>>, id: u64) {
    below(
        h,
        QuicEvent::Opened {
            stream: id,
            local: false,
        },
    );
    drain(h);
}

fn field(name: &[u8], value: &[u8]) -> Result<Field, u64> {
    Ok(Field {
        name: Vec::<u8>::copy(name)?,
        value: Vec::<u8>::copy(value)?,
    })
}

fn request() -> Result<Vec<Field>, u64> {
    Ok(alloc::vec![
        field(b":method", b"POST")?,
        field(b":scheme", b"https")?,
        field(b":path", b"/")?,
        field(b":authority", b"example.test")?
    ])
}

fn response() -> Result<Vec<Field>, u64> {
    Ok(alloc::vec![field(b":status", b"200")?])
}

fn headers(fields: &[Field]) -> Result<Vec<u8>, u64> {
    let mut wire = Vec::new();
    frame(1, &encode(fields, 4096)?, &mut wire, 4096)?;
    Ok(wire)
}

fn data(h: &mut Http3<Vec<u8>>, id: u64, bytes: Vec<u8>) {
    let length = bytes.len();
    below(
        h,
        QuicEvent::Data {
            stream: id,
            bytes,
            length,
        },
    );
}

#[test]
fn zero_capacity_rejects_every_encoder_instruction_at_every_split() -> Result<(), u64> {
    for instruction in [
        alloc::vec![0x20],
        alloc::vec![0x21],
        alloc::vec![0x3f, 0],
        alloc::vec![0x80, 0],
    ] {
        for cut in 0..=instruction.len() {
            let mut h = machine(2)?;
            open(&mut h, 2);
            data(&mut h, 2, alloc::vec![2]);
            let (first, second) = instruction.split_at(cut);
            data(&mut h, 2, first.to_vec());
            data(&mut h, 2, second.to_vec());
            assert!(matches!(
                Source::<Event<Vec<u8>>>::next(&mut h),
                Some(Event::Error {
                    error: code::QPACK_ENCODER_STREAM_ERROR
                })
            ));
        }
    }
    Ok(())
}

#[test]
fn admission_refuses_without_changing_existing_requests_and_resets_keep_room() -> Result<(), u64> {
    for limit in 1..8usize {
        let mut h = machine(limit)?;
        for i in 0..limit {
            open(&mut h, (i as u64).saturating_mul(4));
        }
        let before = h.counts();
        let timers = h.timers.next_deadline();
        let extra = (limit as u64).saturating_mul(4);
        open(&mut h, extra);
        assert!(h.error.is_none());
        assert!(h.counts().0 > before.0 && h.counts().1 == before.1);
        assert!(h.timers.next_deadline() == timers);
        for i in 0..limit {
            let slot = h.slots.get(i).ok_or(code::INTERNAL_ERROR)?;
            assert!(slot.pending && slot.state == State::Headers);
        }
        let retained = h.slots.len();
        for _ in 0..100 {
            below(
                &mut h,
                QuicEvent::Reset {
                    stream: 0,
                    sending: false,
                    error: code::REQUEST_CANCELLED,
                },
            );
        }
        assert!(h.slots.len() == retained);
        assert!(!admit(h.counts().0, h.counts().1, &h.settings));
        // The control releases a reset immediately: repeated resets then make
        // the same finite concurrency limit admit unlimited unfinished work.
        let mut control = machine(limit)?;
        let mut admitted_by_control = 0usize;
        for i in 0..100u64 {
            let id = i.saturating_mul(4);
            open(&mut control, id);
            if control.slots.first().ok_or(code::INTERNAL_ERROR)?.pending {
                admitted_by_control = admitted_by_control.saturating_add(1);
            }
            below(
                &mut control,
                QuicEvent::Reset {
                    stream: id,
                    sending: false,
                    error: code::REQUEST_CANCELLED,
                },
            );
            // Deliberately model the incorrect immediate-close policy.
            control.slots.clear();
            control.timers.cancel(&id);
        }
        assert!(admitted_by_control > limit);
    }
    Ok(())
}

#[test]
fn request_body_and_trailers_survive_every_byte_boundary_and_obey_read_credit() -> Result<(), u64> {
    let body = b"request body";
    let mut wire = headers(&request()?)?;
    frame(0, body, &mut wire, 4096)?;
    frame(
        1,
        &encode(&[field(b"checksum", b"ok")?], 4096)?,
        &mut wire,
        4096,
    )?;
    for cut in 0..=wire.len() {
        let mut h = machine(2)?;
        open(&mut h, 0);
        data(
            &mut h,
            0,
            Vec::<u8>::copy(wire.get(..cut).ok_or(code::INTERNAL_ERROR)?)?,
        );
        data(
            &mut h,
            0,
            Vec::<u8>::copy(wire.get(cut..).ok_or(code::INTERNAL_ERROR)?)?,
        );
        below(&mut h, QuicEvent::End { stream: 0 });
        assert!(matches!(
            Source::<Event<Vec<u8>>>::next(&mut h),
            Some(Event::Request { .. })
        ));
        assert!(Source::<Event<Vec<u8>>>::next(&mut h).is_none());
        let mut received = Vec::new();
        for _ in body {
            above(&mut h, Command::Read { stream: 0, more: 1 });
            match Source::<Event<Vec<u8>>>::next(&mut h) {
                Some(Event::Data { bytes, .. }) => {
                    assert!(bytes.len() <= 1);
                    received.extend_from_slice(bytes.as_ref());
                }
                _ => return Err(code::INTERNAL_ERROR),
            }
        }
        assert!(received.as_slice() == body);
        resume(&mut h);
        assert!(matches!(
            Source::<Event<Vec<u8>>>::next(&mut h),
            Some(Event::Trailers { .. })
        ));
        resume(&mut h);
        assert!(matches!(
            Source::<Event<Vec<u8>>>::next(&mut h),
            Some(Event::End { .. })
        ));
        assert!(h.error.is_none());
    }
    Ok(())
}

#[test]
fn stalled_stream_does_not_block_another_answer_or_control_command() -> Result<(), u64> {
    let mut h = machine(3)?;
    for id in [0, 4] {
        open(&mut h, id);
        data(&mut h, id, headers(&request()?)?);
    }
    for _ in 0..2 {
        assert!(matches!(
            Source::<Event<Vec<u8>>>::next(&mut h),
            Some(Event::Request { .. })
        ));
    }
    for id in [0, 4] {
        above(
            &mut h,
            Command::Answer {
                stream: id,
                fields: response()?,
            },
        );
    }
    below(
        &mut h,
        QuicEvent::Writable {
            stream: 4,
            more: 4096,
        },
    );
    let out = drain(&mut h);
    let mut progressed = false;
    for command in out {
        if let QuicCommand::Write { stream, bytes } = command {
            assert!(stream != 0);
            progressed |= !bytes.is_empty();
        }
    }
    assert!(progressed);
    above(&mut h, Command::Reject { stream: 0 });
    let mut reset = false;
    for command in drain(&mut h) {
        if let QuicCommand::Reset { stream: 0, .. } = command {
            reset = true;
        }
    }
    assert!(reset);
    Ok(())
}

#[test]
fn body_writes_reserve_framing_and_over_credit_resets_only_the_flow() -> Result<(), u64> {
    let mut h = machine(2)?;
    open(&mut h, 0);
    open(&mut h, 4);
    data(&mut h, 0, headers(&request()?)?);
    assert!(matches!(
        Source::<Event<Vec<u8>>>::next(&mut h),
        Some(Event::Request { .. })
    ));
    above(
        &mut h,
        Command::Answer {
            stream: 0,
            fields: response()?,
        },
    );
    below(
        &mut h,
        QuicEvent::Writable {
            stream: 0,
            more: 4096,
        },
    );
    drain(&mut h);
    let credit = match Source::<Event<Vec<u8>>>::next(&mut h) {
        Some(Event::Writable { more, .. }) => more,
        _ => return Err(code::INTERNAL_ERROR),
    };
    for _ in 0..credit {
        above(
            &mut h,
            Command::Write {
                stream: 0,
                bytes: Piece::new(alloc::vec![b'x']),
            },
        );
    }
    let slot = h
        .slots
        .get(h.find(0).ok_or(code::INTERNAL_ERROR)?)
        .ok_or(code::INTERNAL_ERROR)?;
    assert!(slot.tx.len() <= h.settings.buffer && slot.state != State::Resetting);
    above(
        &mut h,
        Command::Write {
            stream: 0,
            bytes: Piece::new(alloc::vec![b'x']),
        },
    );
    let first = h
        .slots
        .get(h.find(0).ok_or(code::INTERNAL_ERROR)?)
        .ok_or(code::INTERNAL_ERROR)?;
    let other = h
        .slots
        .get(h.find(4).ok_or(code::INTERNAL_ERROR)?)
        .ok_or(code::INTERNAL_ERROR)?;
    assert!(first.state == State::Resetting && other.state == State::Headers);
    assert!(h.error.is_none());
    Ok(())
}

#[test]
fn timed_pending_question_allows_one_answer_and_dead_names_have_no_effect() -> Result<(), u64> {
    let mut h = machine(2)?;
    open(&mut h, 0);
    data(&mut h, 0, headers(&request()?)?);
    Source::<Event<Vec<u8>>>::next(&mut h);
    above(
        &mut h,
        Command::Answer {
            stream: 0,
            fields: response()?,
        },
    );
    let written = h.slots.first().ok_or(code::INTERNAL_ERROR)?.tx.len();
    above(
        &mut h,
        Command::Answer {
            stream: 0,
            fields: response()?,
        },
    );
    assert!(h.slots.first().ok_or(code::INTERNAL_ERROR)?.tx.len() == written);
    open(&mut h, 4);
    h.step(
        Time(100),
        &mut FromIter(core::iter::empty::<Command<Vec<u8>>>()),
    );
    let slot = h
        .slots
        .get(h.find(4).ok_or(code::INTERNAL_ERROR)?)
        .ok_or(code::INTERNAL_ERROR)?;
    assert!(slot.state == State::Resetting);
    below(&mut h, QuicEvent::Closed { stream: 4 });
    while Source::<Event<Vec<u8>>>::next(&mut h).is_some() {}
    let retained = h.slots.len();
    above(
        &mut h,
        Command::Answer {
            stream: 4,
            fields: response()?,
        },
    );
    above(
        &mut h,
        Command::Read {
            stream: 4,
            more: usize::MAX,
        },
    );
    assert!(h.slots.len() == retained && h.find(4).is_none());
    Ok(())
}

#[test]
fn critical_streams_require_settings_and_reject_duplicates_and_closure() -> Result<(), u64> {
    for invalid in 0..3 {
        let mut h = machine(2)?;
        open(&mut h, 2);
        let mut wire = alloc::vec![0];
        if invalid == 0 {
            frame(7, &[0], &mut wire, 4096)?;
        } else {
            frame(4, &[], &mut wire, 4096)?;
        }
        data(&mut h, 2, wire);
        if invalid == 1 {
            open(&mut h, 6);
            data(&mut h, 6, alloc::vec![0]);
        } else if invalid == 2 {
            below(&mut h, QuicEvent::End { stream: 2 });
        }
        assert!(matches!(
            Source::<Event<Vec<u8>>>::next(&mut h),
            Some(Event::Error { .. })
        ));
        assert!(Source::<Event<Vec<u8>>>::next(&mut h).is_none());
    }
    Ok(())
}

#[test]
fn data_before_headers_and_data_after_trailers_are_connection_errors() -> Result<(), u64> {
    for before in [true, false] {
        let mut h = machine(1)?;
        open(&mut h, 0);
        if !before {
            data(&mut h, 0, headers(&request()?)?);
            Source::<Event<Vec<u8>>>::next(&mut h);
            data(&mut h, 0, headers(&[field(b"trailer", b"value")?])?);
            Source::<Event<Vec<u8>>>::next(&mut h);
        }
        let mut wire = Vec::new();
        frame(0, b"body", &mut wire, 4096)?;
        data(&mut h, 0, wire);
        assert!(h.error.is_some());
    }
    Ok(())
}

#[test]
fn static_and_huffman_fields_are_decoded_and_dynamic_references_are_rejected() -> Result<(), u64> {
    let mut wire = Vec::new();
    emit(
        qpack::Section::Prefix(qpack::Prefix {
            insert_count: 0,
            sign: false,
            delta_base: 0,
        })
        .emitter(&[], false)
        .or(Err(code::INTERNAL_ERROR))?,
        &mut wire,
        4096,
    )?;
    for index in [17, 23, 1] {
        emit(
            qpack::Section::Indexed {
                is_static: true,
                index,
            }
            .emitter(&[], false)
            .or(Err(code::INTERNAL_ERROR))?,
            &mut wire,
            4096,
        )?;
    }
    let name = b"example.test";
    emit(
        qpack::Section::LiteralWithNameRef {
            never_indexed: true,
            is_static: true,
            index: 0,
            value: literal(name),
        }
        .emitter(name, true)
        .or(Err(code::INTERNAL_ERROR))?,
        &mut wire,
        4096,
    )?;
    let fields = decode(Time(0), &wire, 4096)?;
    assert!(fields_valid(&fields, false, false).is_ok());
    let authority = fields.last().ok_or(code::INTERNAL_ERROR)?;
    assert!(authority.value.as_slice() == name);
    let mut dynamic = Vec::new();
    emit(
        qpack::Section::Prefix(qpack::Prefix {
            insert_count: 1,
            sign: false,
            delta_base: 0,
        })
        .emitter(&[], false)
        .or(Err(code::INTERNAL_ERROR))?,
        &mut dynamic,
        4096,
    )?;
    assert!(decode(Time(0), &dynamic, 4096).is_err());
    Ok(())
}

#[test]
fn cancellation_is_terminal_and_cannot_release_a_queued_finish() -> Result<(), u64> {
    let mut h = machine(2)?;
    open(&mut h, 0);
    data(&mut h, 0, headers(&request()?)?);
    Source::<Event<Vec<u8>>>::next(&mut h);
    above(
        &mut h,
        Command::Answer {
            stream: 0,
            fields: response()?,
        },
    );
    above(&mut h, Command::Finish { stream: 0 });
    below(
        &mut h,
        QuicEvent::Reset {
            stream: 0,
            sending: false,
            error: code::REQUEST_CANCELLED,
        },
    );
    assert!(matches!(
        Source::<Event<Vec<u8>>>::next(&mut h),
        Some(Event::Reset { .. })
    ));
    below(
        &mut h,
        QuicEvent::Reset {
            stream: 0,
            sending: true,
            error: code::REQUEST_CANCELLED,
        },
    );
    assert!(Source::<Event<Vec<u8>>>::next(&mut h).is_none());
    for command in drain(&mut h) {
        assert!(!matches!(
            command,
            QuicCommand::Finish { .. } | QuicCommand::Write { .. }
        ));
    }
    below(&mut h, QuicEvent::Closed { stream: 0 });
    assert!(Source::<Event<Vec<u8>>>::next(&mut h).is_none());
    assert!(h.find(0).is_none());
    Ok(())
}

#[test]
fn declared_response_lengths_bound_writes_and_must_be_met_before_finish() -> Result<(), u64> {
    for oversized in [false, true] {
        let mut h = machine(1)?;
        open(&mut h, 0);
        data(&mut h, 0, headers(&request()?)?);
        Source::<Event<Vec<u8>>>::next(&mut h);
        let mut fields = response()?;
        fields.push(field(b"content-length", b"1")?);
        above(&mut h, Command::Answer { stream: 0, fields });
        below(
            &mut h,
            QuicEvent::Writable {
                stream: 0,
                more: 4096,
            },
        );
        drain(&mut h);
        assert!(matches!(
            Source::<Event<Vec<u8>>>::next(&mut h),
            Some(Event::Writable { .. })
        ));
        if oversized {
            above(
                &mut h,
                Command::Write {
                    stream: 0,
                    bytes: Piece::new(alloc::vec![1, 2]),
                },
            );
        } else {
            above(&mut h, Command::Finish { stream: 0 });
        }
        assert!(matches!(
            Source::<Event<Vec<u8>>>::next(&mut h),
            Some(Event::Reset { .. })
        ));
        assert!(h.error.is_none());
    }
    Ok(())
}

#[test]
fn peer_field_limit_refuses_only_the_response_that_exceeds_it() -> Result<(), u64> {
    let mut h = machine(2)?;
    open(&mut h, 2);
    let setting = fictionet_protocols::http3::Setting {
        id: integer(6)?,
        value: integer(0)?,
    };
    let mut payload = Vec::new();
    emit(
        fictionet_protocols::http3::Setting::emitter(&setting, &[])
            .or(Err(code::INTERNAL_ERROR))?,
        &mut payload,
        4096,
    )?;
    let mut control = alloc::vec![0];
    frame(4, &payload, &mut control, 4096)?;
    data(&mut h, 2, control);
    open(&mut h, 0);
    open(&mut h, 4);
    data(&mut h, 0, headers(&request()?)?);
    assert!(matches!(
        Source::<Event<Vec<u8>>>::next(&mut h),
        Some(Event::Request { .. })
    ));
    above(
        &mut h,
        Command::Answer {
            stream: 0,
            fields: response()?,
        },
    );
    assert!(matches!(
        Source::<Event<Vec<u8>>>::next(&mut h),
        Some(Event::Reset { .. })
    ));
    let other = h
        .slots
        .get(h.find(4).ok_or(code::INTERNAL_ERROR)?)
        .ok_or(code::INTERNAL_ERROR)?;
    assert!(other.pending && other.state == State::Headers && h.error.is_none());
    Ok(())
}

#[test]
fn direct_quic_stream_calls_deliver_a_request_and_response() -> Result<(), u64> {
    use crate::quic_streams::{Frame as QFrame, Input as QInput, Settings as QSettings, Streams};
    let limits = QSettings {
        server: true,
        send_capacity: 4096,
        receive_capacity: 4096,
        peer_max_data: 65536,
        peer_bidi_local: 4096,
        peer_bidi_remote: 4096,
        peer_uni: 4096,
        peer_streams_bidi: 8,
        peer_streams_uni: 8,
        receive_max_data: 65536,
        receive_streams_bidi: 8,
        receive_streams_uni: 8,
    };
    let mut quic = Streams::<Vec<u8>>::new(limits).or(Err(code::INTERNAL_ERROR))?;
    let mut h = machine(2)?;
    let bytes = headers(&request()?)?;
    let length = bytes.len();
    quic.step(
        Time(0),
        &mut FromIter(core::iter::once(QInput::Frame(QFrame::Stream {
            stream: 0,
            offset: 0,
            bytes: Piece::new(bytes),
            length,
            fin: true,
        }))),
    );
    SM::<QuicEvent<Vec<u8>>>::step(&mut h, Time(0), &mut quic);
    SM::<QuicCommand<Vec<u8>>>::step(&mut quic, Time(0), &mut h);
    quic.step(
        Time(0),
        &mut FromIter(core::iter::once(QuicCommand::Buffer(alloc::vec![0; 4096]))),
    );
    SM::<QuicEvent<Vec<u8>>>::step(&mut h, Time(0), &mut quic);
    assert!(matches!(
        Source::<Event<Vec<u8>>>::next(&mut h),
        Some(Event::Request { .. })
    ));
    above(
        &mut h,
        Command::Answer {
            stream: 0,
            fields: response()?,
        },
    );
    above(&mut h, Command::Finish { stream: 0 });
    SM::<QuicCommand<Vec<u8>>>::step(&mut quic, Time(0), &mut h);
    let mut response_bytes = Vec::new();
    let mut finished = false;
    let mut running = true;
    while running {
        quic.step(
            Time(0),
            &mut FromIter(core::iter::once(QInput::Buffer(alloc::vec![0; 4096]))),
        );
        match Source::<QFrame<Vec<u8>>>::next(&mut quic) {
            Some(QFrame::Stream {
                stream: 0,
                bytes,
                length,
                fin,
                ..
            }) => {
                append(
                    &mut response_bytes,
                    bytes.as_ref().get(..length).ok_or(code::INTERNAL_ERROR)?,
                    4096,
                )?;
                finished |= fin;
            }
            Some(QFrame::Close { .. }) => return Err(code::INTERNAL_ERROR),
            Some(_) => {}
            None => running = false,
        }
    }
    let mut parser = fictionet_protocols::http3::Frame::parser();
    parser.step(Time(0), &mut Piece::new(response_bytes.as_slice()));
    let result = parser
        .next()
        .ok_or(code::INTERNAL_ERROR)?
        .or(Err(code::INTERNAL_ERROR))?
        .found();
    match result.payload {
        fictionet_protocols::http3::Payload::Headers(span) => {
            let fields = decode(
                Time(0),
                span.of(&response_bytes).ok_or(code::INTERNAL_ERROR)?,
                4096,
            )?;
            assert!(fields_valid(&fields, false, true).is_ok());
        }
        _ => return Err(code::INTERNAL_ERROR),
    }
    assert!(finished && h.error.is_none());
    Ok(())
}
