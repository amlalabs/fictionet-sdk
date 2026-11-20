//! Scenarios of tokio-modbus 0.17's codec tests (`src/codec/tcp.rs` and
//! `src/codec/mod.rs`), written again as our own tests, and the requests
//! on which tokio-modbus 0.17.0 panics, found by the lane's differential
//! sweep. tokio-modbus decodes structure only and leaves quantity limits to
//! the application; this crate applies the application protocol's
//! per-function checks, so where tokio-modbus accepts a request outside a
//! function's range, the test states the check that refuses it here.

mod support;

use fictionet_proto_modbus::modbus::{
    DeviceIdCode, Frame, MeiRequest, MultipleWriteFunction, ReadFunction, ReadRange, ReadResponse,
    ResponseError, SingleWriteRequest, frame, read_response,
};
use support::{Refusal, Request, adu, bits, decode, framed, refusal, words};

/// `decode_header_fragment`: six bytes are not yet a header.
#[test]
fn header_fragment() {
    assert!(matches!(
        frame(&[0x00, 0x11, 0x00, 0x00, 0x00, 0x00]),
        Frame::NeedMore
    ));
}

/// `decode_partly_received_message`: a length of 3 with one PDU byte so
/// far.
#[test]
fn partly_received_message() {
    assert!(matches!(
        frame(&[0x10, 0x01, 0x00, 0x00, 0x00, 0x03, 0xFE, 0x02]),
        Frame::NeedMore
    ));
}

/// `decode_exception_message`: an exception PDU of two bytes and one byte
/// of the next ADU, which stays in the stream.
#[test]
fn exception_message() {
    let stream = [0x10, 0x01, 0x00, 0x00, 0x00, 0x03, 0xFE, 0x82, 0x03, 0x00];
    let (header, pdu, end) = framed(&stream);
    assert_eq!((header.transaction, header.unit), (0x1001, 0xFE));
    assert_eq!(pdu, [0x82, 0x03]);
    assert_eq!(&stream[end..], [0x00]);
    let request = ReadRange {
        start: 0,
        quantity: 1,
    };
    assert!(matches!(
        read_response(ReadFunction::DiscreteInputs, request, pdu),
        Ok(ReadResponse::Exception {
            function: 0x82,
            code: 3
        })
    ));
}

/// `decode_with_invalid_protocol_id`: protocol 3312. tokio-modbus refuses
/// it in the codec; here framing keeps the stream boundary and hands the
/// identifier on, and discarding the indication is the messaging layer's
/// [TCP 4.4.2.2]. The boundary is what framing must get right: the next
/// ADU starts where the length says.
#[test]
fn invalid_protocol_identifier() {
    let stream = [
        0x10, 0x01, 0x33, 0x12, 0x00, 0x03, 0xFE, 0x00, 0x02, 0x66, 0x82, 0x03, 0x00,
    ];
    let (header, pdu, end) = framed(&stream);
    assert_eq!(header.protocol, 0x3312);
    assert_eq!(pdu, [0x00, 0x02]);
    assert_eq!(end, 9);
}

/// `encode_read_request`: an MBAP header of transaction, protocol 0,
/// length 6 and unit, then the PDU.
#[test]
fn encode_read_request() {
    let pdu = [0x01, 0x00, 0x12, 0x00, 0x04];
    let wire = adu(0x1001, 0xFE, &pdu);
    assert_eq!(&wire[..7], [0x10, 0x01, 0x00, 0x00, 0x00, 0x06, 0xFE]);
    assert_eq!(&wire[7..], pdu);
}

/// `deserialize_requests`: each request decodes to the same fields as in
/// tokio-modbus, and the malformed ones are refused.
#[test]
fn requests() {
    assert_eq!(refusal(&[]), Refusal::Empty);
    assert_eq!(refusal(&[0x01]), Refusal::Length);
    assert_eq!(refusal(&[0x01, 0x00, 0x00, 0x22]), Refusal::Length);
    for (pdu, function, start, quantity) in [
        (&[0x01, 0x00, 0x12, 0x00, 0x04][..], 1, 0x12, 4),
        (&[0x02, 0x00, 0x03, 0x00, 19][..], 2, 0x03, 19),
        (&[0x04, 0x00, 0x09, 0x00, 0x4D][..], 4, 0x09, 77),
        (&[0x03, 0x00, 0x09, 0x00, 0x4D][..], 3, 0x09, 77),
    ] {
        let Ok(Request::Read(found, range)) = decode(pdu) else {
            panic!("{pdu:02X?} is a read request");
        };
        let code = match found {
            ReadFunction::Coils => 1,
            ReadFunction::DiscreteInputs => 2,
            ReadFunction::HoldingRegisters => 3,
            ReadFunction::InputRegisters => 4,
        };
        assert_eq!(
            (code, range.start, range.quantity),
            (function, start, quantity)
        );
    }
    assert!(matches!(
        decode(&[0x05, 0x12, 0x34, 0xFF, 0x00]),
        Ok(Request::Single(SingleWriteRequest::Coil {
            address: 0x1234,
            on: true
        }))
    ));
    assert!(matches!(
        decode(&[0x06, 0x00, 0x07, 0xAB, 0xCD]),
        Ok(Request::Single(SingleWriteRequest::Register {
            address: 0x07,
            value: 0xABCD
        }))
    ));

    // Four coils need one byte, not two.
    assert_eq!(
        refusal(&[0x0F, 0x33, 0x11, 0x00, 0x04, 0x02, 0b0000_1101]),
        Refusal::ByteCount
    );
    let coils = [0x0F, 0x33, 0x11, 0x00, 0x04, 0x01, 0b0000_1101];
    let Ok(Request::Multiple(MultipleWriteFunction::Coils, write)) = decode(&coils) else {
        panic!("four coils in one byte");
    };
    assert_eq!(write.start, 0x3311);
    assert_eq!(
        bits(write.values.of(&coils[1..]).unwrap(), 4),
        [true, false, true, true]
    );

    // Two registers need four bytes, not five.
    assert_eq!(
        refusal(&[0x10, 0x00, 0x06, 0x00, 0x02, 0x05, 0xAB, 0xCD, 0xEF, 0x12]),
        Refusal::ByteCount
    );
    let registers = [0x10, 0x00, 0x06, 0x00, 0x02, 0x04, 0xAB, 0xCD, 0xEF, 0x12];
    let Ok(Request::Multiple(MultipleWriteFunction::Registers, write)) = decode(&registers) else {
        panic!("two registers in four bytes");
    };
    assert_eq!(write.start, 0x06);
    assert_eq!(
        words(write.values.of(&registers[1..]).unwrap()),
        [0xABCD, 0xEF12]
    );

    assert!(matches!(decode(&[0x11]), Ok(Request::Empty(_))));
    let Ok(Request::Mask(mask)) = decode(&[0x16, 0xAB, 0xCD, 0xEF, 0x12, 0x23, 0x45]) else {
        panic!("a mask write");
    };
    assert_eq!(
        (mask.address, mask.and_mask, mask.or_mask),
        (0xABCD, 0xEF12, 0x2345)
    );

    assert_eq!(
        refusal(&[
            0x17, 0x00, 0x05, 0x00, 0x33, 0x00, 0x03, 0x00, 0x02, 0x05, 0xAB, 0xCD, 0xEF, 0x12,
        ]),
        Refusal::ByteCount
    );
    let read_write = [
        0x17, 0x00, 0x05, 0x00, 0x33, 0x00, 0x03, 0x00, 0x02, 0x04, 0xAB, 0xCD, 0xEF, 0x12,
    ];
    let Ok(Request::ReadWrite(request)) = decode(&read_write) else {
        panic!("a read/write request");
    };
    assert_eq!(
        (
            request.read.start,
            request.read.quantity,
            request.write.start
        ),
        (0x05, 51, 0x03)
    );
    assert_eq!(
        words(request.values.of(&read_write[1..]).unwrap()),
        [0xABCD, 0xEF12]
    );

    let file = [
        0x14, 0x0E, 0x06, 0x00, 0x04, 0x00, 0x01, 0x00, 0x02, 0x06, 0x00, 0x03, 0x00, 0x09, 0x00,
        0x02,
    ];
    let Ok(Request::File(span)) = decode(&file) else {
        panic!("a Read File Record request");
    };
    let groups: Vec<Vec<u16>> = span
        .of(&file[1..])
        .unwrap()
        .chunks(7)
        .map(|group| words(&group[1..]))
        .collect();
    assert_eq!(groups, [vec![4, 1, 2], vec![3, 9, 2]]);

    assert!(matches!(
        decode(&[0x18, 0x04, 0xDE]),
        Ok(Request::Fifo(0x04DE))
    ));
    assert!(matches!(
        decode(&[0x2B, 0x0E, 0x01, 0x01]),
        Ok(Request::Mei(MeiRequest::DeviceId {
            code: DeviceIdCode::Basic,
            object_id: 1
        }))
    ));
}

/// `deserialize_responses` for the four reads. tokio-modbus does not know
/// the request and unpacks whole bytes; here each reply is read against
/// the request a client sent.
#[test]
fn read_responses() {
    for quantity in [4, 8] {
        let request = ReadRange { start: 0, quantity };
        for (function, code) in [(ReadFunction::Coils, 1), (ReadFunction::DiscreteInputs, 2)] {
            let reply = [code, 1, 0b0000_1001];
            let Ok(ReadResponse::Normal(span)) = read_response(function, request, &reply) else {
                panic!("{reply:02X?} answers {quantity} bits");
            };
            let found = bits(span.of(&reply).unwrap(), quantity.into());
            assert_eq!(&found[..4], [true, false, false, true]);
            assert!(found[4..].iter().all(|bit| !bit));
        }
    }
    let request = ReadRange {
        start: 0,
        quantity: 2000,
    };
    for (function, code) in [(ReadFunction::Coils, 1), (ReadFunction::DiscreteInputs, 2)] {
        let mut reply = vec![code, 250];
        reply.resize(252, 0xFF);
        let Ok(ReadResponse::Normal(span)) = read_response(function, request, &reply) else {
            panic!("2000 bits in 250 bytes");
        };
        assert!(
            bits(span.of(&reply).unwrap(), 2000)
                .into_iter()
                .all(|bit| bit)
        );
    }
    let three = ReadRange {
        start: 0,
        quantity: 3,
    };
    let reply = [4, 0x06, 0xAA, 0x00, 0xCC, 0xBB, 0xEE, 0xDD];
    assert!(matches!(
        read_response(ReadFunction::InputRegisters, three, &reply),
        Ok(ReadResponse::Normal(span)) if words(span.of(&reply).unwrap()) == [0xAA00, 0xCCBB, 0xEEDD]
    ));
    let two = ReadRange {
        start: 0,
        quantity: 2,
    };
    let reply = [3, 0x04, 0xAA, 0x00, 0x11, 0x11];
    assert!(matches!(
        read_response(ReadFunction::HoldingRegisters, two, &reply),
        Ok(ReadResponse::Normal(span)) if words(span.of(&reply).unwrap()) == [0xAA00, 0x1111]
    ));
}

/// `exception_response_from_bytes`: 79 02 is not an exception (the high
/// bit is clear); 83 02 is Illegal Data Address for function 03.
#[test]
fn exception_responses() {
    let request = ReadRange {
        start: 0,
        quantity: 1,
    };
    assert!(matches!(
        read_response(ReadFunction::HoldingRegisters, request, &[0x79, 0x02]),
        Err(ResponseError::UnexpectedFunctionCode)
    ));
    assert!(matches!(
        read_response(ReadFunction::HoldingRegisters, request, &[0x83, 0x02]),
        Ok(ReadResponse::Exception {
            function: 0x83,
            code: 2
        })
    ));
}

/// Requests on which tokio-modbus 0.17.0 panics (difftest finding 1,
/// class d): a Write Multiple Coils whose quantity needs more bytes than
/// its byte count gives indexes past the data, and a register quantity
/// whose doubling overflows 16 bits. [APP 6.11, 6.12, 6.17] require
/// exception 03 for each; here every one is refused by the quantity or
/// byte count check.
#[test]
fn requests_that_panic_tokio_modbus() {
    assert_eq!(
        refusal(&[0x0F, 0xFF, 0xFF, 0x00, 0x02, 0x00]),
        Refusal::ByteCount
    );
    assert_eq!(
        refusal(&[0x0F, 0x00, 0x00, 0x00, 0x09, 0x01, 0xFF]),
        Refusal::ByteCount
    );
    assert_eq!(
        refusal(&[0x0F, 0x00, 0x79, 0xFF, 0xFE, 0x00]),
        Refusal::Quantity
    );
    assert_eq!(
        refusal(&[0x10, 0x00, 0x7B, 0x80, 0x00, 0x00]),
        Refusal::Quantity
    );
    assert_eq!(
        refusal(&[0x17, 0x20, 0x6E, 0xFF, 0xFF, 0x8B, 0x3E, 0xFF, 0x00, 0x00]),
        Refusal::Quantity
    );
}
