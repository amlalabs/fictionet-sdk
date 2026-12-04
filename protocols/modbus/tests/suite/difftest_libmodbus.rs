//! Scenarios of libmodbus's `tests/unit-test-client.c` and
//! `unit-test-server.c`, written again as our own tests at the PDU and
//! MBAP level. libmodbus drives a live client against a live server with a
//! device map; this crate has the wire codec only, so each scenario keeps
//! the property the application protocol fixes for the bytes on the wire:
//! which requests are refused and by which check, and which responses a
//! client accepts for the request it sent. Scenarios that depend on a
//! device map, timers, sockets or a dispatch the crate does not have are
//! listed in the lane's findings file.

use crate::support;

use fictionet_proto_modbus::modbus::{
    MultipleWriteFunction, ReadFunction, ReadRange, ReadResponse, ResponseError, encode_exception,
    read_response,
};
use support::{
    Refusal, Request, adu, bits, decode, drive, framed, needs_more_until_whole, refusal, words,
};

/// The device map of the libmodbus unit tests (`unit-test.h.in`).
const BITS_ADDRESS: u16 = 0x130;
const BITS_NB: u16 = 0x25;
const BITS_TAB: [u8; 5] = [0xCD, 0x6B, 0xB2, 0x0E, 0x1B];
const INPUT_BITS_ADDRESS: u16 = 0x1C4;
const INPUT_BITS_NB: u16 = 0x16;
const INPUT_BITS_TAB: [u8; 3] = [0xAC, 0xDB, 0x35];
const REGISTERS_ADDRESS: u16 = 0x160;
const REGISTERS_TAB: [u16; 3] = [0x022B, 0x0001, 0x0064];

fn pdu(code: u8, fields: &[u16], tail: &[u8]) -> Vec<u8> {
    let mut bytes = vec![code];
    for field in fields {
        bytes.extend_from_slice(&field.to_be_bytes());
    }
    bytes.extend_from_slice(tail);
    bytes
}

fn register_bytes(values: &[u16]) -> Vec<u8> {
    values
        .iter()
        .flat_map(|value| value.to_be_bytes())
        .collect()
}

/// A normal read response for `values` already packed or as words.
fn read_reply(code: u8, data: &[u8]) -> Vec<u8> {
    let mut bytes = vec![code, data.len() as u8];
    bytes.extend_from_slice(data);
    bytes
}

/// "TEST WRITE/READ: COIL BITS": write one coil on, then read the 37 coils
/// of the map back packed as `BITS_TAB`.
#[test]
fn coil_bits_write_then_read() {
    assert!(matches!(
        decode(&pdu(0x05, &[BITS_ADDRESS, 0xFF00], &[])),
        Ok(Request::Single(_))
    ));
    let mut write = pdu(0x0F, &[BITS_ADDRESS, BITS_NB], &[BITS_TAB.len() as u8]);
    write.extend_from_slice(&BITS_TAB);
    let Ok(Request::Multiple(MultipleWriteFunction::Coils, parsed)) = decode(&write) else {
        panic!("libmodbus's write of 37 coils is a request");
    };
    assert_eq!((parsed.start, parsed.quantity), (BITS_ADDRESS, BITS_NB));
    assert_eq!(parsed.values.of(&write[1..]), Some(&BITS_TAB[..]));

    let request = ReadRange::new(BITS_ADDRESS, BITS_NB);
    let reply = read_reply(0x01, &BITS_TAB);
    let Ok(ReadResponse::Normal(span)) = read_response(ReadFunction::Coils, request, &reply) else {
        panic!("the server's packed coils answer the read");
    };
    let values = span.of(&reply).unwrap();
    assert_eq!(
        bits(values, BITS_NB.into()),
        bits(&BITS_TAB, BITS_NB.into())
    );
}

/// "DISCRETE INPUTS": the 22 inputs packed as `INPUT_BITS_TAB`.
#[test]
fn discrete_inputs_read() {
    let request = ReadRange::new(INPUT_BITS_ADDRESS, INPUT_BITS_NB);
    assert!(matches!(
        decode(&pdu(
            0x02,
            &[request.start.get(), request.quantity.get()],
            &[]
        )),
        Ok(Request::Read(ReadFunction::DiscreteInputs, _))
    ));
    let reply = read_reply(0x02, &INPUT_BITS_TAB);
    assert!(matches!(
        read_response(ReadFunction::DiscreteInputs, request, &reply),
        Ok(ReadResponse::Normal(span)) if span.of(&reply) == Some(&INPUT_BITS_TAB[..])
    ));
}

/// "HOLDING REGISTERS": one register 1234, then three, then zero
/// registers, which a server refuses with exception 03.
#[test]
fn holding_registers_write_then_read() {
    assert!(matches!(
        decode(&pdu(0x06, &[REGISTERS_ADDRESS, 0x1234], &[])),
        Ok(Request::Single(_))
    ));
    let one = ReadRange::new(REGISTERS_ADDRESS, 1);
    let reply = read_reply(0x03, &[0x12, 0x34]);
    assert!(matches!(
        read_response(ReadFunction::HoldingRegisters, one, &reply),
        Ok(ReadResponse::Normal(span)) if words(span.of(&reply).unwrap()) == [0x1234]
    ));

    let values = register_bytes(&REGISTERS_TAB);
    let mut write = pdu(0x10, &[REGISTERS_ADDRESS, 3], &[6]);
    write.extend_from_slice(&values);
    let Ok(Request::Multiple(MultipleWriteFunction::Registers, parsed)) = decode(&write) else {
        panic!("libmodbus's write of three registers is a request");
    };
    assert_eq!(words(parsed.values.of(&write[1..]).unwrap()), REGISTERS_TAB);

    let three = ReadRange::new(REGISTERS_ADDRESS, 3);
    let reply = read_reply(0x03, &values);
    assert!(matches!(
        read_response(ReadFunction::HoldingRegisters, three, &reply),
        Ok(ReadResponse::Normal(span)) if words(span.of(&reply).unwrap()) == REGISTERS_TAB
    ));

    assert_eq!(
        refusal(&pdu(0x03, &[REGISTERS_ADDRESS, 0], &[])),
        Refusal::Quantity
    );
}

/// "modbus_write_and_read_registers": write two zero registers from the
/// second address and read all three back.
#[test]
fn write_and_read_registers() {
    let mut request = pdu(
        0x17,
        &[REGISTERS_ADDRESS, 3, REGISTERS_ADDRESS + 1, 2],
        &[4],
    );
    request.extend_from_slice(&[0; 4]);
    let Ok(Request::ReadWrite(parsed)) = decode(&request) else {
        panic!("a Read/Write Multiple Registers request");
    };
    assert_eq!(
        (parsed.read.start.get(), parsed.read.quantity.get()),
        (REGISTERS_ADDRESS, 3)
    );
    assert_eq!(
        (parsed.write.start.get(), parsed.write.quantity.get()),
        (REGISTERS_ADDRESS + 1, 2)
    );
    assert_eq!(words(parsed.values.of(&request[1..]).unwrap()), [0, 0]);
}

/// "INPUT REGISTERS": the one input register, 000A.
#[test]
fn input_registers_read() {
    let request = ReadRange::new(0x108, 1);
    let reply = read_reply(0x04, &[0x00, 0x0A]);
    assert!(matches!(
        read_response(ReadFunction::InputRegisters, request, &reply),
        Ok(ReadResponse::Normal(span)) if words(span.of(&reply).unwrap()) == [0x000A]
    ));
}

/// "Write mask": AND 00F2, OR 0025 on the first register.
#[test]
fn write_mask() {
    let Ok(Request::Mask(write)) = decode(&pdu(0x16, &[REGISTERS_ADDRESS, 0xF2, 0x25], &[])) else {
        panic!("a Mask Write Register request");
    };
    assert_eq!(
        (
            write.address.get(),
            write.and_mask.get(),
            write.or_mask.get()
        ),
        (REGISTERS_ADDRESS, 0xF2, 0x25)
    );
}

/// "TEST ILLEGAL DATA ADDRESS", the part that does not need a device map:
/// a span that runs past address FFFF is an address error (exception 02)
/// for every function with a span, after the quantity is checked.
#[test]
fn spans_past_the_address_space() {
    for code in 1..=4 {
        assert_eq!(refusal(&pdu(code, &[0xFFFF, 2], &[])), Refusal::Address);
        assert!(decode(&pdu(code, &[0xFFFF, 1], &[])).is_ok());
    }
    assert_eq!(
        refusal(&pdu(0x0F, &[0xFFFF, 9], &[2, 0xFF, 0x01])),
        Refusal::Address
    );
    assert_eq!(
        refusal(&pdu(0x10, &[0xFFFE, 3], &[6, 0, 0, 0, 0, 0, 0])),
        Refusal::Address
    );
    assert_eq!(
        refusal(&pdu(0x17, &[0xFFFF, 2, 0, 1], &[2, 0, 0])),
        Refusal::Address
    );
    assert_eq!(
        refusal(&pdu(0x17, &[0, 1, 0xFFFF, 2], &[4, 0, 0, 0, 0])),
        Refusal::Address
    );
}

/// "TEST TOO MANY DATA ERROR": one more value than each function allows
/// is a quantity error (exception 03), with a byte count that matches the
/// quantity so that no other check fires first.
#[test]
fn too_many_data() {
    for (code, over) in [(1, 2001), (2, 2001), (3, 126), (4, 126)] {
        assert_eq!(
            refusal(&pdu(code, &[REGISTERS_ADDRESS, over], &[])),
            Refusal::Quantity
        );
    }
    let mut coils = pdu(0x0F, &[BITS_ADDRESS, 1969], &[247]);
    coils.resize(coils.len() + 247, 0);
    assert_eq!(refusal(&coils), Refusal::Quantity);
    let mut registers = pdu(0x10, &[REGISTERS_ADDRESS, 124], &[248]);
    registers.resize(registers.len() + 248, 0);
    // 248 value bytes do not fit a PDU of 253: the PDU size is checked
    // before anything else.
    assert_eq!(refusal(&registers), Refusal::PduTooLong);
    let mut registers = pdu(0x10, &[REGISTERS_ADDRESS, 124], &[6]);
    registers.resize(registers.len() + 6, 0);
    assert_eq!(refusal(&registers), Refusal::Quantity);
}

/// `test_server`'s crafted requests: zero values and one too many for
/// every read function and for Read/Write Multiple Registers, then the
/// writes with a quantity too large and with a quantity at the maximum
/// but a byte count of 6. libmodbus expects exception 03 for each; here
/// the quantity check refuses the first ones and the byte count the last.
#[test]
fn crafted_requests_are_value_errors() {
    for (code, over) in [(1, 2001), (2, 2001), (3, 126), (4, 126)] {
        for quantity in [0, over] {
            assert_eq!(
                refusal(&pdu(code, &[REGISTERS_ADDRESS, quantity], &[])),
                Refusal::Quantity
            );
        }
    }
    for quantity in [0, 126] {
        assert_eq!(
            refusal(&pdu(
                0x17,
                &[REGISTERS_ADDRESS, quantity, 0, 1],
                &[2, 0x12, 0x34]
            )),
            Refusal::Quantity
        );
    }
    let values = [0x02, 0x2B, 0x00, 0x01, 0x00, 0x64];
    for (code, over) in [(0x10, 124), (0x0F, 1969)] {
        assert_eq!(
            refusal(&pdu(code, &[REGISTERS_ADDRESS, 0], &[0])),
            Refusal::Quantity
        );
        let mut write = pdu(code, &[REGISTERS_ADDRESS, over], &[6]);
        write.extend_from_slice(&values);
        assert_eq!(refusal(&write), Refusal::Quantity);
    }
    for (code, max) in [(0x10, 123), (0x0F, 1968)] {
        let mut write = pdu(code, &[REGISTERS_ADDRESS, max], &[6]);
        write.extend_from_slice(&values);
        assert_eq!(refusal(&write), Refusal::ByteCount);
    }
    // Each is answered with the function's exception PDU and code 03.
    for code in [1_u8, 2, 3, 4, 0x0F, 0x10, 0x17] {
        let exception = drive::same_in_any_room(|| encode_exception(code | 0x80, 3).unwrap());
        assert_eq!(exception, [code | 0x80, 3]);
    }
}

/// "Return an exception on unknown function code": function 42 has no
/// decoder, and its exception PDU is C2 01.
#[test]
fn unknown_function_code() {
    assert_eq!(refusal(&[0x42, 0, 0, 0, 0]), Refusal::NoDecoder);
    let exception = drive::same_in_any_room(|| encode_exception(0xC2, 1).unwrap());
    assert_eq!(exception, [0xC2, 0x01]);
}

/// "TEST BAD RESPONSE ERROR": the server answers a read of two registers
/// with one. The client must refuse it [TCP 4.4.1.3].
#[test]
fn response_with_fewer_values_than_requested() {
    let request = ReadRange::new(REGISTERS_ADDRESS, 2);
    assert!(matches!(
        read_response(
            ReadFunction::HoldingRegisters,
            request,
            &[0x03, 0x02, 0x02, 0x2B]
        ),
        Err(ResponseError::ByteCountMismatch)
    ));
    // A byte count that agrees with the request but data that does not.
    assert!(matches!(
        read_response(
            ReadFunction::HoldingRegisters,
            request,
            &[0x03, 0x04, 0x02, 0x2B]
        ),
        Err(ResponseError::LengthMismatch)
    ));
}

/// "TEST MANUAL EXCEPTION": the server answers with exception 06 (server
/// busy), a negative confirmation.
#[test]
fn server_busy_exception() {
    let request = ReadRange::new(0x170, 3);
    assert!(matches!(
        read_response(ReadFunction::HoldingRegisters, request, &[0x83, 0x06]),
        Ok(ReadResponse::Exception {
            function: 0x83,
            code: 6
        })
    ));
}

/// "Response with an invalid TID or slave": the server answers a read of
/// one register with a well-formed reply under another transaction
/// identifier. The PDU alone would be a positive confirmation, so only the
/// identifier can reject it; the engine's test of the same scenario
/// (`engines/modbus/tests/difftest_libmodbus.rs`) checks that it does.
#[test]
fn reply_under_another_transaction_identifier() {
    let wire = adu(0x0BAD, 0xFF, &[0x03, 0x02, 0x00, 0x00]);
    let (header, reply, end) = framed(&wire);
    assert_eq!(
        (header.transaction.get(), header.unit, end),
        (0x0BAD, 0xFF, wire.len())
    );
    let request = ReadRange::new(0x171, 1);
    assert!(matches!(
        read_response(ReadFunction::HoldingRegisters, request, reply),
        Ok(ReadResponse::Normal(_))
    ));
}

/// The byte-timeout test: the server sends its reply one byte at a time.
/// Nothing is framed before the last byte; then the reply reads whole.
#[test]
fn reply_sent_one_byte_at_a_time() {
    let wire = [
        0x00, 0x1C, 0x00, 0x00, 0x00, 0x05, 0xFF, 0x03, 0x02, 0x00, 0x00,
    ];
    needs_more_until_whole(&wire);
    let (header, reply, _) = framed(&wire);
    assert_eq!(header.transaction.get(), 0x001C);
    let request = ReadRange::new(0x173, 1);
    assert!(matches!(
        read_response(ReadFunction::HoldingRegisters, request, reply),
        Ok(ReadResponse::Normal(span)) if words(span.of(reply).unwrap()) == [0]
    ));
}

/// "modbus_send_raw_request" of a read of five registers and its reply:
/// 12 bytes of request ADU, 19 bytes of reply ADU.
#[test]
fn raw_request_and_confirmation() {
    let request_pdu = pdu(0x03, &[REGISTERS_ADDRESS, 5], &[]);
    let request = adu(0x0002, 0xFF, &request_pdu);
    assert_eq!(request.len(), 7 + 5);
    let Ok(Request::Read(ReadFunction::HoldingRegisters, range)) = decode(framed(&request).1)
    else {
        panic!("the raw request is a read");
    };
    let reply = adu(0x0002, 0xFF, &read_reply(0x03, &[0; 10]));
    assert_eq!(reply.len(), 7 + 12);
    assert!(matches!(
        read_response(ReadFunction::HoldingRegisters, range, framed(&reply).1),
        Ok(ReadResponse::Normal(_))
    ));
}

/// libmodbus reports every exception code from 01 to 0B as the server's
/// exception, 07 Negative Acknowledge included, and tokio-modbus 0.17 any
/// code at all. [APP 4.1] defines the exception PDU's second byte as a
/// "MODBUS Exception Code Defined in table "MODBUS Exception Codes" (see
/// section 7)", and [TCP 4.4.1.3] gives a response of incorrect format a
/// negative confirmation. So a read of holding registers takes the codes
/// of its Error row ([APP 6.3]: 01 to 04), Server Device Busy
/// ([TCP 4.4.2.2]) and the gateway codes 0A and 0B ([APP 7]). It refuses
/// 05 (programming commands), 08 (functions 20 and 21) and every value the
/// table does not define, 00 and 07 among them. The two references are
/// wider than the documents here.
#[test]
fn exception_codes_follow_the_table_and_the_error_row() {
    let request = ReadRange::new(REGISTERS_ADDRESS, 1);
    for code in 0..=u8::MAX {
        let reply = read_response(ReadFunction::HoldingRegisters, request, &[0x83, code]);
        if matches!(code, 1..=4 | 6 | 0x0A | 0x0B) {
            assert!(
                matches!(
                    reply,
                    Ok(ReadResponse::Exception { function: 0x83, code: found }) if found == code
                ),
                "exception code {code:#04X}"
            );
        } else {
            assert!(
                matches!(reply, Err(ResponseError::BadExceptionCode)),
                "exception code {code:#04X}"
            );
        }
    }
}
