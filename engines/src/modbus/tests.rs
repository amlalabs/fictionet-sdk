use super::*;
use fictionet_core::FromIter;
use rmodbus::{
    ModbusProto,
    client::ModbusRequest,
    server::{ModbusFrame, storage::ModbusStorageSmall},
};

extern crate std;
use std::vec::Vec;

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

fn drive_server<'a, const N: usize>(
    server: &mut Server<&'a [u8], N>,
    bytes: &'a [u8],
) -> Result<Packet, wire::Error> {
    server.step(
        Time(0),
        &mut FromIter([ServerInput::Bytes(Piece::new(bytes))].into_iter()),
    );
    match server.next() {
        Some(Ok(packet)) => Ok(packet),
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

fn independent_server(
    request: &[u8],
    unit: u8,
    storage: &mut ModbusStorageSmall,
) -> Result<Vec<u8>, rmodbus::ErrorKind> {
    let mut buffer = [0; 256];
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
        &mut FromIter([ClientInput::Request(Piece::new(request))].into_iter()),
    );
    match client.next() {
        Some(ClientOutput::Send(packet)) => Ok(packet),
        _ => Err(Flaw::Cut.into()),
    }
}

fn receive<'a>(client: &mut Client<&'a [u8]>, response: &'a [u8]) -> Option<ClientOutput> {
    client.step(
        Time(0),
        &mut FromIter([ClientInput::Bytes(Piece::new(response))].into_iter()),
    );
    client.next()
}

#[test]
fn independent_client_and_server_preserve_the_process_image() -> TestResult {
    for function in [1, 2, 3, 4, 5, 6, 15, 16] {
        for value in [0, 1, 0xa55a, u16::MAX] {
            let address = 7u16;
            let quantity = 3u16;
            let (reference, request) = make(function, address, quantity, value, value, 9)?;
            let mut server = Server::<&[u8], 32>::new();
            for (i, cell) in server.holding_registers.iter_mut().enumerate() {
                *cell = (i as u16).wrapping_mul(value);
            }
            server.input_registers = server.holding_registers;
            let before = server.holding_registers;
            let before_coils = server.coils;
            let response = drive_server(&mut server, &request)?;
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
                assert!(server.holding_registers == before && server.coils == before_coils);
            } else {
                reference.parse_ok(response.as_ref())?;
                assert!(server.holding_registers.iter().zip(before).enumerate().all(
                    |(i, (after, old))| {
                        (i >= usize::from(address)
                            && i < usize::from(address).saturating_add(usize::from(quantity)))
                            || *after == old
                    }
                ));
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
                let actual = drive_server(&mut server, &read)?;
                let frame = parse(Frame::parser(), actual.as_ref())?;
                let reference_frame = parse(Frame::parser(), &expected)?;
                assert!(frame.pdu.of(actual.as_ref()) == reference_frame.pdu.of(&expected));
            }
            let mut storage = ModbusStorageSmall::new();
            let independent = independent_server(&request, 9, &mut storage)?;
            let mut client = Client::new();
            let outbound = submit(&mut client, &request)?;
            assert!(outbound.as_ref() == request.as_slice());
            assert!(matches!(
                receive(&mut client, &independent),
                Some(ClientOutput::Reply(_))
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
                let original = parse(Frame::parser(), &request)?;
                let altered = parse(Frame::parser(), &response)?;
                if field != 0 {
                    assert!(
                        original.transaction == altered.transaction,
                        "the id-only control accepts an unrelated response"
                    );
                }
                let mut client = Client::new();
                submit(&mut client, &request)?;
                assert!(receive(&mut client, &response).is_none());
                assert!(client.phase == Phase::Waiting);
                assert!(matches!(
                    receive(&mut client, &request),
                    Some(ClientOutput::Reply(_))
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
        let mut server = Server::<&[u8], 4>::new();
        let mut inputs = FromIter(
            [
                ServerInput::Bytes(Piece::new(front)),
                ServerInput::Bytes(Piece::new(back)),
            ]
            .into_iter(),
        );
        let mut ids = Vec::new();
        for _ in 0..6 {
            server.step(Time(0), &mut inputs);
            if server.output.is_some() {
                assert!(server.step(Time(1), &mut inputs).is_none());
            }
            if let Some(Ok(packet)) = server.next() {
                ids.push(parse(Frame::parser(), packet.as_ref())?.transaction);
            }
        }
        let requested = [
            parse(Frame::parser(), &first)?.transaction,
            parse(Frame::parser(), &second)?.transaction,
        ];
        assert!(ids.iter().eq(requested.iter()));
        assert!(server.holding_registers.first() == Some(&written));
    }
    Ok(())
}

#[test]
fn invalid_requests_do_not_mutate_storage_and_bad_headers_close() -> TestResult {
    for function in [1, 2, 3, 4, 5, 6, 15, 16] {
        let (_, request) = make(function, 3, 3, 7, 13, 6)?;
        let mut server = Server::<&[u8], 0>::new();
        let response = drive_server(&mut server, &request)?;
        let frame = parse(Frame::parser(), response.as_ref())?;
        assert!(
            matches!(parse(Response::parser(), frame.pdu.of(response.as_ref()).ok_or(Flaw::Span)?)?, Response::Exception(code, error) if code == function && error == Exception::IllegalDataAddress.code())
        );
    }
    let (_, valid) = make(16, 1, 3, 91, 13, 6)?;
    for offset in [2usize, 5, 12] {
        let mut malformed = valid.clone();
        *malformed.get_mut(offset).ok_or(Flaw::Span)? = 0xff;
        let mut server = Server::<&[u8], 8>::new();
        let before = server.holding_registers;
        server.step(
            Time(0),
            &mut FromIter([ServerInput::Bytes(Piece::new(malformed.as_slice()))].into_iter()),
        );
        assert!(server.holding_registers == before);
        if offset < 6 {
            assert!(matches!(server.next(), Some(Err(_))));
            assert!(
                server
                    .step(
                        Time(1),
                        &mut FromIter(
                            [ServerInput::Bytes(Piece::new(valid.as_slice()))].into_iter()
                        )
                    )
                    .is_none()
            );
        } else {
            assert!(matches!(server.next(), Some(Ok(_))));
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
            let mut client = Client::new();
            submit(&mut client, &request)?;
            let first = receive(&mut client, front);
            let second = receive(&mut client, back);
            let replies = [first, second]
                .into_iter()
                .filter(|out| matches!(out, Some(ClientOutput::Reply(_))))
                .count();
            assert!(replies == 1 && client.phase == Phase::Idle);
        }
        let mut unrelated = response.clone();
        *unrelated.get_mut(6).ok_or(Flaw::Span)? ^= 1;
        unrelated.extend_from_slice(&response);
        let mut client = Client::new();
        submit(&mut client, &request)?;
        assert!(receive(&mut client, &unrelated).is_none());
        client.step(Time(0), &mut FromIter(core::iter::empty()));
        assert!(matches!(client.next(), Some(ClientOutput::Reply(_))));
    }
    Ok(())
}

#[test]
fn read_confirmations_require_the_requested_count_and_zero_padding() -> TestResult {
    for function in [1, 2, 3, 4] {
        let (_, request) = make(function, 0, 3, 0, 71, 9)?;
        let (_, other) = make(function, 0, 9, 0, 71, 9)?;
        let response = independent_server(&other, 9, &mut ModbusStorageSmall::new())?;
        let mut client = Client::new();
        submit(&mut client, &request)?;
        assert!(receive(&mut client, &response).is_none());
        assert!(client.phase == Phase::Waiting);
        let mut response = independent_server(&request, 9, &mut ModbusStorageSmall::new())?;
        if function <= 2 {
            *response.last_mut().ok_or(Flaw::Cut)? |= 0x80;
            assert!(receive(&mut client, &response).is_none());
            assert!(client.phase == Phase::Waiting);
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
            let mut server = Server::<&[u8], 2048>::new();
            for (offset, cell) in server.coils.iter_mut().enumerate() {
                *cell = offset % 3 == 0;
            }
            server.discrete_inputs = server.coils;
            for (offset, cell) in server.holding_registers.iter_mut().enumerate() {
                *cell = (offset as u16).rotate_left(3);
            }
            server.input_registers = server.holding_registers;
            let response = drive_server(&mut server, &request)?;
            if function <= 2 {
                let mut values = Vec::new();
                reference.parse_bool(response.as_ref(), &mut values)?;
                assert!(values.len() == usize::from(quantity));
                assert!(values.iter().enumerate().all(|(offset, bit)| {
                    server
                        .coils
                        .get(usize::from(address).saturating_add(offset))
                        == Some(bit)
                }));
            } else {
                let mut values = Vec::new();
                reference.parse_u16(response.as_ref(), &mut values)?;
                assert!(values.len() == usize::from(quantity));
                assert!(values.iter().enumerate().all(|(offset, word)| {
                    server
                        .holding_registers
                        .get(usize::from(address).saturating_add(offset))
                        == Some(word)
                }));
            }
            let mut client = Client::new();
            submit(&mut client, &request)?;
            assert!(matches!(
                receive(&mut client, response.as_ref()),
                Some(ClientOutput::Reply(_))
            ));
        }
    }
    Ok(())
}
