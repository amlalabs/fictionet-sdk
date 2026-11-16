use super::*;
use fictionet_core::FromIter;
use rmodbus::{
    ModbusProto,
    client::ModbusRequest,
    server::{
        ModbusFrame,
        storage::{ModbusStorage, ModbusStorageSmall},
    },
};

extern crate std;
use std::vec::Vec;

#[test]
fn questions_allow_one_valid_answer_and_drain_dead_commands() -> TestResult {
    let (_, first) = make(6, 7, 1, 91, 17, 3)?;
    let (_, second) = make(6, 8, 1, 92, 18, 3)?;
    let mut server = Server::<Vec<u8>, 2>::new(20);
    let mut ids = Vec::new();
    for request in [&first, &second] {
        server.step(
            Time(0),
            &mut FromIter([WireInput::Bytes(Piece::new(request.clone()))].into_iter()),
        );
        let Some(ServerEvent::Request { id, packet }) = Source::<ServerEvent>::next(&mut server)
        else {
            return Err(Flaw::Cut.into());
        };
        assert!(packet.as_ref() == request.as_slice());
        ids.push(id);
        assert!(Source::<WireOutput>::next(&mut server).is_none());
    }
    let first_id = *ids.first().ok_or(Flaw::Cut)?;
    let second_id = *ids.last().ok_or(Flaw::Cut)?;
    assert!(first_id < second_id);
    assert!(Source::<ServerEvent>::next(&mut server).is_none());
    let mut wrong = second.clone();
    *wrong.get_mut(6).ok_or(Flaw::Span)? ^= 1;
    let mut commands = FromIter(
        [
            ServerCommand::Answer {
                id: second_id,
                bytes: Piece::new(wrong),
            },
            ServerCommand::Answer {
                id: second_id,
                bytes: Piece::new(second.clone()),
            },
            ServerCommand::Answer {
                id: second_id,
                bytes: Piece::new(second.clone()),
            },
        ]
        .into_iter(),
    );
    server.step(Time(1), &mut commands);
    assert!(commands.0.len() == 0);
    let Some(WireOutput::Send(packet)) = Source::<WireOutput>::next(&mut server) else {
        return Err(Flaw::Cut.into());
    };
    let (reference, _) = make(6, 8, 1, 92, 18, 3)?;
    reference.parse_ok(packet.as_ref())?;
    assert!(Source::<WireOutput>::next(&mut server).is_none());
    assert!(
        server
            .slots
            .iter()
            .any(|slot| matches!(slot, Slot::Question { id, told: true, .. } if *id == first_id))
    );
    server.step(
        Time(2),
        &mut FromIter(
            [ServerCommand::Answer {
                id: first_id,
                bytes: Piece::new(first.clone()),
            }]
            .into_iter(),
        ),
    );
    let Some(WireOutput::Send(packet)) = Source::<WireOutput>::next(&mut server) else {
        return Err(Flaw::Cut.into());
    };
    let (reference, _) = make(6, 7, 1, 91, 17, 3)?;
    reference.parse_ok(packet.as_ref())?;
    server.step(
        Time(3),
        &mut FromIter(
            [
                ServerCommand::Answer {
                    id: first_id,
                    bytes: Piece::new(first),
                },
                ServerCommand::Answer {
                    id: second_id,
                    bytes: Piece::new(second),
                },
            ]
            .into_iter(),
        ),
    );
    assert!(Source::<WireOutput>::next(&mut server).is_none());
    assert!(server.slots.iter().all(|slot| matches!(slot, Slot::Empty)));
    Ok(())
}

#[test]
fn deadlines_retire_offered_and_delivered_questions_without_reusing_names() -> TestResult {
    for deliver in [false, true] {
        let (_, request) = make(6, 2, 1, 41, 9, 3)?;
        let mut server = Server::<Vec<u8>, 1>::new(10);
        server.step(
            Time(5),
            &mut FromIter([WireInput::Bytes(Piece::new(request.clone()))].into_iter()),
        );
        let old = if deliver {
            match Source::<ServerEvent>::next(&mut server) {
                Some(ServerEvent::Request { id, .. }) => id,
                _ => return Err(Flaw::Cut.into()),
            }
        } else {
            match server.slots.first() {
                Some(Slot::Question { id, .. }) => *id,
                _ => return Err(Flaw::Span.into()),
            }
        };
        let next = server.step(
            Time(6),
            &mut FromIter(core::iter::empty::<ServerCommand<Vec<u8>>>()),
        );
        assert!(next.is_some_and(|deadline| deadline > Time(6) && deadline <= Time(15)));
        server.step(
            Time(15),
            &mut FromIter(
                [ServerCommand::Answer {
                    id: old,
                    bytes: Piece::new(request.clone()),
                }]
                .into_iter(),
            ),
        );
        assert!(Source::<ServerEvent>::next(&mut server).is_none());
        let Some(WireOutput::Send(packet)) = Source::<WireOutput>::next(&mut server) else {
            return Err(Flaw::Cut.into());
        };
        let frame = parse(Frame::parser(), Time(0), packet.as_ref())?;
        assert!(matches!(
            parse(Response::parser(), Time(0), frame.pdu.of(packet.as_ref()).ok_or(Flaw::Span)?)?,
            Response::Exception(_, error) if error == Exception::ServerDeviceFailure.code()
        ));
        server.step(
            Time(16),
            &mut FromIter([WireInput::Bytes(Piece::new(request.clone()))].into_iter()),
        );
        let Some(ServerEvent::Request { id, .. }) = Source::<ServerEvent>::next(&mut server) else {
            return Err(Flaw::Cut.into());
        };
        assert!(id > old);
        server.step(
            Time(17),
            &mut FromIter(
                [ServerCommand::Answer {
                    id: old,
                    bytes: Piece::new(request.clone()),
                }]
                .into_iter(),
            ),
        );
        assert!(Source::<WireOutput>::next(&mut server).is_none());
        server.step(
            Time(17),
            &mut FromIter(
                [ServerCommand::Answer {
                    id,
                    bytes: Piece::new(request),
                }]
                .into_iter(),
            ),
        );
        assert!(matches!(
            Source::<WireOutput>::next(&mut server),
            Some(WireOutput::Send(_))
        ));
    }
    Ok(())
}

#[test]
fn full_tables_hold_bytes_while_answers_for_other_questions_progress() -> TestResult {
    let (_, request) = make(6, 0, 1, 91, 13, 3)?;
    let mut server = Server::<Vec<u8>, 2>::new(10);
    let mut ids = Vec::new();
    for _ in 0..2 {
        server.step(
            Time(0),
            &mut FromIter([WireInput::Bytes(Piece::new(request.clone()))].into_iter()),
        );
        let Some(ServerEvent::Request { id, .. }) = Source::<ServerEvent>::next(&mut server) else {
            return Err(Flaw::Cut.into());
        };
        ids.push(id);
    }
    let mut incoming = FromIter([WireInput::Bytes(Piece::new(request.clone()))].into_iter());
    server.step(Time(1), &mut incoming);
    assert!(incoming.0.len() != 0);
    let live = *ids.last().ok_or(Flaw::Cut)?;
    server.step(
        Time(1),
        &mut FromIter(
            [ServerCommand::Answer {
                id: live,
                bytes: Piece::new(request.clone()),
            }]
            .into_iter(),
        ),
    );
    assert!(matches!(
        Source::<WireOutput>::next(&mut server),
        Some(WireOutput::Send(_))
    ));
    server.step(Time(2), &mut incoming);
    assert!(incoming.0.len() == 0);
    let Some(ServerEvent::Request { id, .. }) = Source::<ServerEvent>::next(&mut server) else {
        return Err(Flaw::Cut.into());
    };
    assert!(id > live);
    let mut commands = FromIter(
        [
            ServerCommand::Close,
            ServerCommand::Answer {
                id,
                bytes: Piece::new(request),
            },
        ]
        .into_iter(),
    );
    server.step(Time(3), &mut commands);
    assert!(commands.0.len() == 0);
    assert!(matches!(
        Source::<WireOutput>::next(&mut server),
        Some(WireOutput::Closed(Error::Closed))
    ));
    assert!(matches!(
        Source::<ServerEvent>::next(&mut server),
        Some(ServerEvent::Closed(Error::Closed))
    ));
    assert!(Source::<WireOutput>::next(&mut server).is_none());
    assert!(Source::<ServerEvent>::next(&mut server).is_none());
    Ok(())
}

#[test]
fn client_deadlines_cover_unsent_and_unanswered_requests() -> TestResult {
    let (_, request) = make(6, 0, 1, 91, 13, 3)?;
    for transmit in [false, true] {
        let mut client = Client::new(10);
        client.step(
            Time(5),
            &mut FromIter([ClientCommand::Request(Piece::new(request.as_slice()))].into_iter()),
        );
        if transmit {
            assert!(matches!(
                Source::<WireOutput>::next(&mut client),
                Some(WireOutput::Send(_))
            ));
        }
        client.step(
            Time(15),
            &mut FromIter(core::iter::empty::<WireInput<&[u8]>>()),
        );
        assert!(matches!(
            Source::<WireOutput>::next(&mut client),
            Some(WireOutput::Closed(Error::Timeout))
        ));
        assert!(matches!(
            Source::<ClientEvent>::next(&mut client),
            Some(ClientEvent::Closed(Error::Timeout))
        ));
        assert!(receive(&mut client, &request).is_none());
        assert!(Source::<WireOutput>::next(&mut client).is_none());
    }
    Ok(())
}

#[test]
fn exhausted_names_and_clock_boundaries_never_wrap() -> TestResult {
    let (_, request) = make(6, 0, 1, 91, 13, 3)?;
    let mut server = Server::<Vec<u8>, 1>::new(u64::MAX);
    server.next_id = Some(u64::MAX);
    server.step(
        Time(1),
        &mut FromIter([WireInput::Bytes(Piece::new(request.clone()))].into_iter()),
    );
    let Some(ServerEvent::Request { id, .. }) = Source::<ServerEvent>::next(&mut server) else {
        return Err(Flaw::Cut.into());
    };
    assert!(server.next_id.is_none());
    let deadline = server.step(
        Time(2),
        &mut FromIter(core::iter::empty::<ServerCommand<Vec<u8>>>()),
    );
    assert!(deadline.is_some_and(|time| time > Time(2)));
    server.step(
        Time(u64::MAX),
        &mut FromIter(
            [ServerCommand::Answer {
                id,
                bytes: Piece::new(request.clone()),
            }]
            .into_iter(),
        ),
    );
    let Some(WireOutput::Send(packet)) = Source::<WireOutput>::next(&mut server) else {
        return Err(Flaw::Cut.into());
    };
    let frame = parse(Frame::parser(), Time(0), packet.as_ref())?;
    assert!(matches!(
        parse(
            Response::parser(),
            Time(0),
            frame.pdu.of(packet.as_ref()).ok_or(Flaw::Span)?
        )?,
        Response::Exception(_, _)
    ));
    server.step(
        Time(u64::MAX),
        &mut FromIter([WireInput::Bytes(Piece::new(request))].into_iter()),
    );
    assert!(matches!(
        Source::<WireOutput>::next(&mut server),
        Some(WireOutput::Closed(Error::Exhausted))
    ));
    Ok(())
}

enum TestError {
    Wire(wire::Error),
    Reference(rmodbus::ErrorKind),
}

impl core::fmt::Debug for TestError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Wire(error) => core::fmt::Debug::fmt(error, f),
            Self::Reference(error) => core::fmt::Debug::fmt(error, f),
        }
    }
}

impl From<wire::Error> for TestError {
    fn from(error: wire::Error) -> Self {
        Self::Wire(error)
    }
}

impl From<Flaw> for TestError {
    fn from(error: Flaw) -> Self {
        Self::Wire(error.into())
    }
}

impl From<rmodbus::ErrorKind> for TestError {
    fn from(error: rmodbus::ErrorKind) -> Self {
        Self::Reference(error)
    }
}

type TestResult = Result<(), TestError>;

fn answer_next<const P: usize, const N: usize>(
    server: &mut Server<Vec<u8>, P>,
    storage: &mut ModbusStorage<N, N, N, N>,
    unit: u8,
) -> TestResult {
    if let Some(ServerEvent::Request { id, packet }) = Source::<ServerEvent>::next(server) {
        assert!(Source::<WireOutput>::next(server).is_none());
        let response = independent_server(packet.as_ref(), unit, storage)?;
        server.step(
            Time(0),
            &mut FromIter(
                [ServerCommand::Answer {
                    id,
                    bytes: Piece::new(response),
                }]
                .into_iter(),
            ),
        );
    }
    Ok(())
}

fn drive_server<const P: usize, const N: usize>(
    server: &mut Server<Vec<u8>, P>,
    storage: &mut ModbusStorage<N, N, N, N>,
    bytes: &[u8],
) -> Result<Packet, TestError> {
    server.step(
        Time(0),
        &mut FromIter([WireInput::Bytes(Piece::new(bytes.to_vec()))].into_iter()),
    );
    let unit = *bytes.get(6).ok_or(Flaw::Cut)?;
    answer_next(server, storage, unit)?;
    match Source::<WireOutput>::next(server) {
        Some(WireOutput::Send(packet)) => Ok(packet),
        _ => Err(Flaw::Cut.into()),
    }
}

fn make(
    function: u8,
    address: u16,
    quantity: u16,
    value: u16,
    transaction: u16,
    unit: u8,
) -> Result<(ModbusRequest, Vec<u8>), rmodbus::ErrorKind> {
    let mut request = ModbusRequest::new_tcp_udp(unit, transaction);
    let mut bytes = Vec::new();
    match function {
        1 => request.generate_get_coils(address, quantity, &mut bytes),
        2 => request.generate_get_discretes(address, quantity, &mut bytes),
        3 => request.generate_get_holdings(address, quantity, &mut bytes),
        4 => request.generate_get_inputs(address, quantity, &mut bytes),
        5 => request.generate_set_coil(address, value != 0, &mut bytes),
        6 => request.generate_set_holding(address, value, &mut bytes),
        15 => request.generate_set_coils_bulk(address, &[true, false, true], &mut bytes),
        _ => request.generate_set_holdings_bulk(
            address,
            &[value, value.rotate_left(1), value.rotate_right(1)],
            &mut bytes,
        ),
    }?;
    Ok((request, bytes))
}

fn independent_server<const N: usize>(
    request: &[u8],
    unit: u8,
    storage: &mut ModbusStorage<N, N, N, N>,
) -> Result<Vec<u8>, rmodbus::ErrorKind> {
    let mut buffer = [0; wire::MAX_FRAME];
    let Some(to) = buffer.get_mut(..request.len()) else {
        return Err(rmodbus::ErrorKind::FrameBroken);
    };
    to.copy_from_slice(request);
    let mut response = Vec::new();
    let mut frame = ModbusFrame::new(unit, &buffer, ModbusProto::TcpUdp, &mut response);
    frame.parse()?;
    if frame.processing_required {
        if frame.readonly {
            frame.process_read(storage)?;
        } else {
            frame.process_write(storage)?;
        }
    }
    frame.finalize_response()?;
    Ok(response)
}

fn submit<'a>(client: &mut Client<&'a [u8]>, request: &'a [u8]) -> Result<Packet, wire::Error> {
    client.step(
        Time(0),
        &mut FromIter([ClientCommand::Request(Piece::new(request))].into_iter()),
    );
    match Source::<WireOutput>::next(client) {
        Some(WireOutput::Send(packet)) => Ok(packet),
        _ => Err(Flaw::Cut.into()),
    }
}

fn receive<'a>(client: &mut Client<&'a [u8]>, response: &'a [u8]) -> Option<ClientEvent> {
    client.step(
        Time(0),
        &mut FromIter([WireInput::Bytes(Piece::new(response))].into_iter()),
    );
    Source::<ClientEvent>::next(client)
}

#[test]
fn independent_client_and_server_preserve_the_process_image() -> TestResult {
    for function in [1, 2, 3, 4, 5, 6, 15, 16] {
        for value in [0, 1, 0xa55a, u16::MAX] {
            let address = 7u16;
            let quantity = 3u16;
            let (reference, request) = make(function, address, quantity, value, value, 9)?;
            let mut server = Server::<Vec<u8>, 2>::new(100);
            let mut image = ModbusStorage::<32, 32, 32, 32>::new();
            for (i, cell) in image.holdings.iter_mut().enumerate() {
                *cell = (i as u16).wrapping_mul(value);
            }
            image.inputs = image.holdings;
            let before = image.holdings;
            let before_coils = image.coils;
            let response = drive_server(&mut server, &mut image, &request)?;
            if function <= 4 {
                if function <= 2 {
                    let mut bits = Vec::new();
                    reference.parse_bool(response.as_ref(), &mut bits)?;
                    assert!(bits.len() == usize::from(quantity));
                    assert!(bits.iter().all(|bit| !bit));
                } else {
                    let mut values = Vec::new();
                    reference.parse_u16(response.as_ref(), &mut values)?;
                    assert!(values.iter().enumerate().all(|(offset, v)| {
                        before.get(usize::from(address).saturating_add(offset)) == Some(v)
                    }));
                    assert!(values.len() == usize::from(quantity));
                }
                assert!(image.holdings == before && image.coils == before_coils);
            } else {
                reference.parse_ok(response.as_ref())?;
                assert!(
                    image
                        .holdings
                        .iter()
                        .zip(before)
                        .enumerate()
                        .all(|(i, (after, old))| {
                            (i >= usize::from(address)
                                && i < usize::from(address).saturating_add(usize::from(quantity)))
                                || *after == old
                        })
                );
                let (_, read) = make(
                    if function == 5 || function == 15 {
                        1
                    } else {
                        3
                    },
                    address,
                    if function == 5 || function == 6 {
                        1
                    } else {
                        quantity
                    },
                    0,
                    19,
                    9,
                )?;
                let mut storage = ModbusStorageSmall::new();
                independent_server(&request, 9, &mut storage)?;
                let expected = independent_server(&read, 9, &mut storage)?;
                let actual = drive_server(&mut server, &mut image, &read)?;
                let frame = parse(Frame::parser(), Time(0), actual.as_ref())?;
                let reference_frame = parse(Frame::parser(), Time(0), &expected)?;
                assert!(frame.pdu.of(actual.as_ref()) == reference_frame.pdu.of(&expected));
            }
            let mut storage = ModbusStorageSmall::new();
            let independent = independent_server(&request, 9, &mut storage)?;
            let mut client = Client::new(100);
            let outbound = submit(&mut client, &request)?;
            assert!(outbound.as_ref() == request.as_slice());
            assert!(matches!(
                receive(&mut client, &independent),
                Some(ClientEvent::Reply(_))
            ));
        }
    }
    Ok(())
}

#[test]
fn same_transaction_does_not_authorize_an_unrelated_write_response() -> TestResult {
    for address in [0, 17, u16::MAX] {
        for value in [0, 0xa55a, u16::MAX] {
            let (_, request) = make(6, address, 1, value, 89, 7)?;
            for field in [0usize, 6, 7, 8, 10] {
                let mut response = request.clone();
                *response.get_mut(field).ok_or(Flaw::Span)? ^= 1;
                let original = parse(Frame::parser(), Time(0), &request)?;
                let altered = parse(Frame::parser(), Time(0), &response)?;
                if field != 0 {
                    assert!(
                        original.transaction == altered.transaction,
                        "the id-only control accepts an unrelated response"
                    );
                }
                let mut client = Client::new(100);
                submit(&mut client, &request)?;
                assert!(receive(&mut client, &response).is_none());
                assert!(matches!(client.phase, Phase::Waiting { .. }));
                assert!(matches!(
                    receive(&mut client, &request),
                    Some(ClientEvent::Reply(_))
                ));
                assert!(client.phase == Phase::Idle);
            }
        }
    }
    Ok(())
}

#[test]
fn tcp_cuts_and_coalescing_preserve_transactions_and_backpressure() -> TestResult {
    let written = 71;
    let (_, first) = make(6, 0, 1, written, 1, 3)?;
    let (_, second) = make(3, 0, 1, 0, 2, 3)?;
    let mut stream = first.clone();
    stream.extend_from_slice(&second);
    for cut in 0..=stream.len() {
        let (front, back) = stream.split_at(cut);
        let mut server = Server::<Vec<u8>, 1>::new(100);
        let mut image = ModbusStorage::<4, 4, 4, 4>::new();
        let mut inputs = FromIter(
            [
                WireInput::Bytes(Piece::new(front.to_vec())),
                WireInput::Bytes(Piece::new(back.to_vec())),
            ]
            .into_iter(),
        );
        let mut ids = Vec::new();
        for _ in 0..6 {
            server.step(Time(0), &mut inputs);
            if server.slots.iter().all(|slot| !matches!(slot, Slot::Empty)) {
                let before = inputs.0.len();
                server.step(Time(0), &mut inputs);
                assert!(inputs.0.len() == before);
            }
            answer_next(&mut server, &mut image, 3)?;
            if let Some(WireOutput::Send(packet)) = Source::<WireOutput>::next(&mut server) {
                ids.push(parse(Frame::parser(), Time(0), packet.as_ref())?.transaction);
            }
        }
        let requested = [
            parse(Frame::parser(), Time(0), &first)?.transaction,
            parse(Frame::parser(), Time(0), &second)?.transaction,
        ];
        assert!(ids.iter().eq(requested.iter()));
        assert!(image.holdings.first() == Some(&written));
    }
    Ok(())
}

#[test]
fn invalid_requests_do_not_mutate_storage_and_bad_headers_close() -> TestResult {
    for function in [1, 2, 3, 4, 5, 6, 15, 16] {
        let (_, request) = make(function, 3, 3, 7, 13, 6)?;
        let mut server = Server::<Vec<u8>, 1>::new(100);
        let mut image = ModbusStorage::<0, 0, 0, 0>::new();
        let response = drive_server(&mut server, &mut image, &request)?;
        let frame = parse(Frame::parser(), Time(0), response.as_ref())?;
        assert!(
            matches!(parse(Response::parser(), Time(0), frame.pdu.of(response.as_ref()).ok_or(Flaw::Span)?)?, Response::Exception(code, error) if code == function && error == Exception::IllegalDataAddress.code())
        );
    }
    let (_, valid) = make(16, 1, 3, 91, 13, 6)?;
    for offset in [2usize, 5, 12] {
        let mut malformed = valid.clone();
        *malformed.get_mut(offset).ok_or(Flaw::Span)? = 0xff;
        let mut server = Server::<Vec<u8>, 1>::new(100);
        let image = ModbusStorage::<8, 8, 8, 8>::new();
        let before = image.holdings;
        server.step(
            Time(0),
            &mut FromIter([WireInput::Bytes(Piece::new(malformed.clone()))].into_iter()),
        );
        assert!(!matches!(
            Source::<ServerEvent>::next(&mut server),
            Some(ServerEvent::Request { .. })
        ));
        assert!(image.holdings == before);
        if offset < 6 {
            assert!(matches!(
                Source::<WireOutput>::next(&mut server),
                Some(WireOutput::Closed(_))
            ));
            assert!(
                server
                    .step(
                        Time(1),
                        &mut FromIter([WireInput::Bytes(Piece::new(valid.clone()))].into_iter())
                    )
                    .is_none()
            );
        } else {
            assert!(matches!(
                Source::<WireOutput>::next(&mut server),
                Some(WireOutput::Send(_))
            ));
        }
    }
    Ok(())
}

#[test]
fn client_confirmation_is_independent_of_tcp_piece_boundaries() -> TestResult {
    for function in [1, 2, 3, 4, 5, 6, 15, 16] {
        let (_, request) = make(function, 5, 3, 0xa55a, 71, 9)?;
        let response = independent_server(&request, 9, &mut ModbusStorageSmall::new())?;
        for cut in 0..=response.len() {
            let (front, back) = response.split_at(cut);
            let mut client = Client::new(100);
            submit(&mut client, &request)?;
            let first = receive(&mut client, front);
            let second = receive(&mut client, back);
            let replies = [first, second]
                .into_iter()
                .filter(|out| matches!(out, Some(ClientEvent::Reply(_))))
                .count();
            assert!(replies == 1 && client.phase == Phase::Idle);
        }
        let mut unrelated = response.clone();
        *unrelated.get_mut(6).ok_or(Flaw::Span)? ^= 1;
        unrelated.extend_from_slice(&response);
        let mut client = Client::new(100);
        submit(&mut client, &request)?;
        assert!(receive(&mut client, &unrelated).is_none());
        client.step(
            Time(0),
            &mut FromIter(core::iter::empty::<WireInput<&[u8]>>()),
        );
        assert!(matches!(
            Source::<ClientEvent>::next(&mut client),
            Some(ClientEvent::Reply(_))
        ));
    }
    Ok(())
}

#[test]
fn read_confirmations_require_the_requested_count_and_zero_padding() -> TestResult {
    for function in [1, 2, 3, 4] {
        let (_, request) = make(function, 0, 3, 0, 71, 9)?;
        let (_, other) = make(function, 0, 9, 0, 71, 9)?;
        let response = independent_server(&other, 9, &mut ModbusStorageSmall::new())?;
        let mut client = Client::new(100);
        submit(&mut client, &request)?;
        assert!(receive(&mut client, &response).is_none());
        assert!(matches!(client.phase, Phase::Waiting { .. }));
        let mut response = independent_server(&request, 9, &mut ModbusStorageSmall::new())?;
        if function <= 2 {
            *response.last_mut().ok_or(Flaw::Cut)? |= 0x80;
            assert!(receive(&mut client, &response).is_none());
            assert!(matches!(client.phase, Phase::Waiting { .. }));
        }
    }
    Ok(())
}

#[test]
fn read_limits_preserve_bit_order_register_order_and_padding() -> TestResult {
    for function in [1, 2, 3, 4] {
        let maximum = if function <= 2 {
            wire::MAX_READ_BITS
        } else {
            wire::MAX_READ_REGISTERS
        };
        for quantity in [1, 7, 8, 9, maximum] {
            let address = 17;
            let (reference, request) = make(function, address, quantity, 0, 71, 9)?;
            let mut server = Server::<Vec<u8>, 1>::new(100);
            let mut image = ModbusStorage::<2048, 2048, 2048, 2048>::new();
            for (offset, cell) in image.coils.iter_mut().enumerate() {
                *cell = offset % 3 == 0;
            }
            image.discretes = image.coils;
            for (offset, cell) in image.holdings.iter_mut().enumerate() {
                *cell = (offset as u16).rotate_left(3);
            }
            image.inputs = image.holdings;
            let response = drive_server(&mut server, &mut image, &request)?;
            if function <= 2 {
                let mut values = Vec::new();
                reference.parse_bool(response.as_ref(), &mut values)?;
                assert!(values.len() == usize::from(quantity));
                assert!(values.iter().enumerate().all(|(offset, bit)| {
                    image.coils.get(usize::from(address).saturating_add(offset)) == Some(bit)
                }));
            } else {
                let mut values = Vec::new();
                reference.parse_u16(response.as_ref(), &mut values)?;
                assert!(values.len() == usize::from(quantity));
                assert!(values.iter().enumerate().all(|(offset, word)| {
                    image
                        .holdings
                        .get(usize::from(address).saturating_add(offset))
                        == Some(word)
                }));
            }
            let mut client = Client::new(100);
            submit(&mut client, &request)?;
            assert!(matches!(
                receive(&mut client, response.as_ref()),
                Some(ClientEvent::Reply(_))
            ));
        }
    }
    Ok(())
}
