//! The worked examples of the Modbus Application Protocol V1.1b3 [APP]
//! and the Messaging on TCP/IP Implementation Guide V1.0b [TCP], through
//! the crate's public decoders and encoders. Every reference
//! implementation's own tests start from these; here each request is
//! decoded field by field, each encoder this crate has must reproduce the
//! example (the encodings leave no choice), and each read response is
//! checked against the request it answers.

use crate::support;

use fictionet_proto_modbus::modbus::{
    DeviceIdCode, DiagnosticRequest, EmptyRequest, MaskWrite, MeiRequest, MultipleWriteFunction,
    ReadFunction, ReadRange, ReadResponse, SingleWriteRequest, encode_exception, encode_mask_write,
    encode_read, read_response,
};
use support::{Request, adu, bits, decode, drive, framed, words};

/// The data of a normal read response to `request`, or a panic.
fn read_data(function: ReadFunction, request: ReadRange, pdu: &[u8]) -> &[u8] {
    match read_response(function, request, pdu) {
        Ok(ReadResponse::Normal(span)) => span.of(pdu).unwrap(),
        other => panic!("{pdu:02X?} answers {request:?}: {other:?}"),
    }
}

/// A read request decodes to its fields and the encoder gives it back.
fn read_example(function: ReadFunction, request: &[u8]) -> ReadRange {
    let Ok(Request::Read(_, range)) = decode(request) else {
        panic!("{request:02X?} is a read request");
    };
    let encoded = drive::same_in_any_room(|| encode_read(function, range).unwrap());
    assert_eq!(encoded, request);
    range
}

/// [APP 6.1] Read coils 20-38: a quantity of 19, three packed bytes.
#[test]
fn read_coils_20_to_38() {
    let request = read_example(ReadFunction::Coils, &[0x01, 0x00, 0x13, 0x00, 0x13]);
    assert_eq!((request.start.get(), request.quantity.get()), (0x13, 19));
    let data = read_data(
        ReadFunction::Coils,
        request,
        &[0x01, 0x03, 0xCD, 0x6B, 0x05],
    );
    // Output 20 is the low bit of CD; outputs 36-38 are the low three bits
    // of 05 and the high five bits are padding.
    let status = bits(data, 19);
    assert_eq!(
        &status[..8],
        &[true, false, true, true, false, false, true, true]
    );
    assert_eq!(&status[16..], &[true, false, true]);
}

/// [APP 6.2] Read discrete inputs 197-218: 22 inputs.
#[test]
fn read_discrete_inputs_197_to_218() {
    let request = read_example(
        ReadFunction::DiscreteInputs,
        &[0x02, 0x00, 0xC4, 0x00, 0x16],
    );
    assert_eq!((request.start.get(), request.quantity.get()), (0xC4, 22));
    let data = read_data(
        ReadFunction::DiscreteInputs,
        request,
        &[0x02, 0x03, 0xAC, 0xDB, 0x35],
    );
    assert_eq!(data, [0xAC, 0xDB, 0x35]);
    // Input 197 is the low bit of AC (off); input 218 is the third bit
    // from the left of 35 (on), the last one used.
    let status = bits(data, 22);
    assert!(!status[0]);
    assert!(status[21]);
}

/// [APP 6.3] Read holding registers 108-110.
#[test]
fn read_holding_registers_108_to_110() {
    let request = read_example(
        ReadFunction::HoldingRegisters,
        &[0x03, 0x00, 0x6B, 0x00, 0x03],
    );
    let data = read_data(
        ReadFunction::HoldingRegisters,
        request,
        &[0x03, 0x06, 0x02, 0x2B, 0x00, 0x00, 0x00, 0x64],
    );
    assert_eq!(words(data), [555, 0, 100]);
}

/// [APP 6.4] Read input register 9.
#[test]
fn read_input_register_9() {
    let request = read_example(
        ReadFunction::InputRegisters,
        &[0x04, 0x00, 0x08, 0x00, 0x01],
    );
    let data = read_data(
        ReadFunction::InputRegisters,
        request,
        &[0x04, 0x02, 0x00, 0x0A],
    );
    assert_eq!(words(data), [10]);
}

/// [APP 6.5] Write coil 173 ON; [APP 6.6] write register 2 to 0003.
#[test]
fn single_writes() {
    assert!(matches!(
        decode(&[0x05, 0x00, 0xAC, 0xFF, 0x00]),
        Ok(Request::Single(SingleWriteRequest::Coil {
            address: 0xAC,
            on: true
        }))
    ));
    assert!(matches!(
        decode(&[0x06, 0x00, 0x01, 0x00, 0x03]),
        Ok(Request::Single(SingleWriteRequest::Register {
            address: 1,
            value: 3
        }))
    ));
}

/// [APP 6.7, 6.9, 6.10, 6.13] The requests with no data.
#[test]
fn requests_with_no_data() {
    for (code, expected) in [
        (0x07, EmptyRequest::ReadExceptionStatus),
        (0x0B, EmptyRequest::GetCommEventCounter),
        (0x0C, EmptyRequest::GetCommEventLog),
        (0x11, EmptyRequest::ReportServerId),
    ] {
        let Ok(Request::Empty(found)) = decode(&[code]) else {
            panic!("{code:02X} with no data is a request");
        };
        assert_eq!(format!("{found:?}"), format!("{expected:?}"));
    }
}

/// [APP 6.8.1] Return Query Data echoes A537.
#[test]
fn diagnostics_return_query_data() {
    let pdu = [0x08, 0x00, 0x00, 0xA5, 0x37];
    let Ok(Request::Diagnostic(DiagnosticRequest::ReturnQueryData(span))) = decode(&pdu) else {
        panic!("subfunction 00 is Return Query Data");
    };
    assert_eq!(span.of(&pdu[1..]), Some(&[0xA5, 0x37][..]));
}

/// [APP 6.11] Write ten coils from coil 20: CD 01.
#[test]
fn write_ten_coils_from_20() {
    let pdu = [0x0F, 0x00, 0x13, 0x00, 0x0A, 0x02, 0xCD, 0x01];
    let Ok(Request::Multiple(MultipleWriteFunction::Coils, write)) = decode(&pdu) else {
        panic!("a Write Multiple Coils request");
    };
    assert_eq!((write.start, write.quantity), (0x13, 10));
    let values = bits(write.values.of(&pdu[1..]).unwrap(), 10);
    assert_eq!(
        values,
        [
            true, false, true, true, false, false, true, true, true, false
        ]
    );
}

/// [APP 6.12] Write two registers from 2: 000A and 0102.
#[test]
fn write_two_registers_from_2() {
    let pdu = [0x10, 0x00, 0x01, 0x00, 0x02, 0x04, 0x00, 0x0A, 0x01, 0x02];
    let Ok(Request::Multiple(MultipleWriteFunction::Registers, write)) = decode(&pdu) else {
        panic!("a Write Multiple Registers request");
    };
    assert_eq!((write.start, write.quantity), (1, 2));
    assert_eq!(words(write.values.of(&pdu[1..]).unwrap()), [0x000A, 0x0102]);
}

/// [APP 6.14] Read two groups: two registers of file 4 from record 1,
/// two of file 3 from record 9.
#[test]
fn read_file_record_two_groups() {
    let pdu = [
        0x14, 0x0E, 0x06, 0x00, 0x04, 0x00, 0x01, 0x00, 0x02, 0x06, 0x00, 0x03, 0x00, 0x09, 0x00,
        0x02,
    ];
    let Ok(Request::File(span)) = decode(&pdu) else {
        panic!("a Read File Record request");
    };
    let groups = span.of(&pdu[1..]).unwrap();
    let groups: Vec<_> = groups
        .chunks(7)
        .map(|group| (group[0], words(&group[1..])))
        .collect();
    assert_eq!(groups, [(6, vec![4, 1, 2]), (6, vec![3, 9, 2])]);
}

/// [APP 6.16] Mask Write register 5 (address 4), AND 00F2, OR 0025. The
/// normal response echoes the request.
#[test]
fn mask_write_register_5() {
    let pdu = [0x16, 0x00, 0x04, 0x00, 0xF2, 0x00, 0x25];
    let Ok(Request::Mask(write)) = decode(&pdu) else {
        panic!("a Mask Write Register request");
    };
    assert_eq!(
        (
            write.address.get(),
            write.and_mask.get(),
            write.or_mask.get()
        ),
        (4, 0xF2, 0x25)
    );
    let echo =
        drive::same_in_any_room(|| encode_mask_write(MaskWrite::new(4, 0xF2, 0x25)).unwrap());
    assert_eq!(echo, pdu);
}

/// [APP 6.17] Read six registers from 4 and write three from 15.
#[test]
fn read_write_multiple_registers() {
    let pdu = [
        0x17, 0x00, 0x03, 0x00, 0x06, 0x00, 0x0E, 0x00, 0x03, 0x06, 0x00, 0xFF, 0x00, 0xFF, 0x00,
        0xFF,
    ];
    let Ok(Request::ReadWrite(request)) = decode(&pdu) else {
        panic!("a Read/Write Multiple Registers request");
    };
    assert_eq!(
        (request.read.start.get(), request.read.quantity.get()),
        (3, 6)
    );
    assert_eq!(
        (request.write.start.get(), request.write.quantity.get()),
        (0x0E, 3)
    );
    assert_eq!(words(request.values.of(&pdu[1..]).unwrap()), [0xFF; 3]);
}

/// [APP 6.18] Read the FIFO queue at pointer 04DE.
#[test]
fn read_fifo_queue() {
    assert!(matches!(
        decode(&[0x18, 0x04, 0xDE]),
        Ok(Request::Fifo(0x04DE))
    ));
}

/// [APP 6.21] Read Device Identification, basic stream from object 0.
#[test]
fn read_device_identification() {
    assert!(matches!(
        decode(&[0x2B, 0x0E, 0x01, 0x00]),
        Ok(Request::Mei(MeiRequest::DeviceId {
            code: DeviceIdCode::Basic,
            object_id: 0
        }))
    ));
}

/// [APP 7] Read coil 1186 (04A1) on a device without it: exception 02.
#[test]
fn exception_example() {
    let request = read_example(ReadFunction::Coils, &[0x01, 0x04, 0xA1, 0x00, 0x01]);
    let exception = drive::same_in_any_room(|| encode_exception(0x81, 0x02).unwrap());
    assert_eq!(exception, [0x81, 0x02]);
    assert!(matches!(
        read_response(ReadFunction::Coils, request, &exception),
        Ok(ReadResponse::Exception {
            function: 0x81,
            code: 0x02
        })
    ));
}

/// [TCP 3.1.3, 4.4.1.1] Reading register 5: transaction 1501, unit FF,
/// length 6.
#[test]
fn tcp_request_adu_example() {
    let pdu = [0x03, 0x00, 0x04, 0x00, 0x01];
    let wire = adu(0x1501, 0xFF, &pdu);
    assert_eq!(
        wire,
        [
            0x15, 0x01, 0x00, 0x00, 0x00, 0x06, 0xFF, 0x03, 0x00, 0x04, 0x00, 0x01
        ]
    );
    let (header, framed_pdu, end) = framed(&wire);
    assert_eq!(
        (
            header.transaction.get(),
            header.protocol.get(),
            header.length.get(),
            header.unit
        ),
        (0x1501, 0, 6, 0xFF)
    );
    assert_eq!((framed_pdu, end), (&pdu[..], wire.len()));
}
