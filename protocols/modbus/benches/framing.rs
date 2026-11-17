use fictionet_codec::emit::Emit;
use fictionet_proto_modbus::modbus::{
    EmptyRequest, MultipleWriteFunction, ReadFunction, ReadRange, SingleWriteFunction, encode_adu,
    encode_exception, encode_mask_write, encode_read, frame, read_diagnostic_request,
    read_empty_request, read_fifo_request, read_file_request, read_mask_write, read_mei_request,
    read_multiple_write, read_read_write, read_request, read_response, read_single_write,
};
use std::hint::black_box;

// Linux reports the running thread's scheduled CPU time in nanoseconds.
// Reading outside the timed loop excludes time spent descheduled under load.
fn cpu_ns() -> u64 {
    std::fs::read_to_string("/proc/thread-self/schedstat")
        .expect("Linux thread CPU accounting")
        .split_whitespace()
        .next()
        .expect("CPU time field")
        .parse()
        .expect("nanosecond count")
}

fn measure<T>(name: &str, length: usize, mut call: impl FnMut() -> T) {
    let iterations = 5_000_000;
    for _ in 0..10_000 {
        black_box(call());
    }
    let start = cpu_ns();
    for _ in 0..iterations {
        black_box(call());
    }
    let elapsed = cpu_ns() - start;
    println!(
        "{name}: {iterations} calls, {elapsed} CPU ns, {:.3} CPU ns/call, {} input bytes",
        elapsed as f64 / iterations as f64,
        length
    );
}

fn frame_cost(name: &str, bytes: &[u8]) {
    measure(name, bytes.len(), || frame(black_box(bytes)));
}

fn adu_cost(name: &str, pdu: &[u8]) {
    let mut room = [0; 260];
    measure(name, pdu.len(), || {
        let written = match encode_adu(
            black_box(0x1501),
            black_box(0),
            black_box(255),
            black_box(pdu),
        ) {
            Some(mut emitter) => emitter.emit(black_box(&mut room)),
            None => (0, true),
        };
        black_box(&room);
        written
    });
}

fn exception_cost(name: &str, function: u8, code: u8) {
    let mut room = [0; 2];
    measure(name, 2, || {
        let written = match encode_exception(black_box(function), black_box(code)) {
            Some(mut emitter) => emitter.emit(black_box(&mut room)),
            None => (0, true),
        };
        black_box(&room);
        written
    });
}

fn read_cost(name: &str, function: ReadFunction, bytes: &[u8]) {
    measure(name, bytes.len(), || {
        read_request(black_box(function), black_box(bytes))
    });
}

fn read_emit_cost(name: &str, function: ReadFunction, range: ReadRange) {
    let mut room = [0; 5];
    measure(name, 5, || {
        let written = match encode_read(black_box(function), black_box(range)) {
            Some(mut emitter) => emitter.emit(black_box(&mut room)),
            None => (0, true),
        };
        black_box(&room);
        written
    });
}

fn response_cost(name: &str, function: ReadFunction, range: ReadRange, bytes: &[u8]) {
    measure(name, bytes.len(), || {
        read_response(black_box(function), black_box(range), black_box(bytes))
    });
}

fn single_write_cost(name: &str, function: SingleWriteFunction, bytes: &[u8]) {
    measure(name, bytes.len(), || {
        read_single_write(black_box(function), black_box(bytes))
    });
}

fn empty_request_cost(name: &str, request: EmptyRequest, bytes: &[u8]) {
    measure(name, bytes.len(), || {
        read_empty_request(black_box(request), black_box(bytes))
    });
}

fn fifo_cost(name: &str, bytes: &[u8]) {
    measure(name, bytes.len(), || read_fifo_request(black_box(bytes)));
}

fn mei_cost(name: &str, bytes: &[u8]) {
    measure(name, bytes.len(), || read_mei_request(black_box(bytes)));
}

fn diagnostic_cost(name: &str, bytes: &[u8]) {
    measure(name, bytes.len(), || {
        read_diagnostic_request(black_box(bytes))
    });
}

fn multiple_write_cost(name: &str, function: MultipleWriteFunction, bytes: &[u8]) {
    measure(name, bytes.len(), || {
        read_multiple_write(black_box(function), black_box(bytes))
    });
}

fn multiple_body(quantity: u16, count: u8, values: usize) -> Vec<u8> {
    let mut bytes = vec![0, 0];
    bytes.extend_from_slice(&quantity.to_be_bytes());
    bytes.push(count);
    bytes.resize(5 + values, 0xA5);
    bytes
}

fn read_write_body(read_quantity: u16, write_quantity: u16, count: u8, words: usize) -> Vec<u8> {
    let mut bytes = vec![0, 3];
    bytes.extend_from_slice(&read_quantity.to_be_bytes());
    bytes.extend_from_slice(&[0, 0x0E]);
    bytes.extend_from_slice(&write_quantity.to_be_bytes());
    bytes.push(count);
    bytes.resize(9 + words, 0x5A);
    bytes
}

fn read_write_cost(name: &str, bytes: &[u8]) {
    measure(name, bytes.len(), || read_read_write(black_box(bytes)));
}

fn compare_read_request(name: &str, bytes: &[u8]) {
    measure(&format!("Fictionet {name}"), bytes.len(), || {
        let found = frame(black_box(bytes));
        let request = match found {
            fictionet_proto_modbus::modbus::Frame::Adu { pdu, .. } => {
                let pdu = &bytes[pdu.start..pdu.end];
                let function = match pdu[0] {
                    1 => ReadFunction::Coils,
                    2 => ReadFunction::DiscreteInputs,
                    3 => ReadFunction::HoldingRegisters,
                    4 => ReadFunction::InputRegisters,
                    _ => return (found, None),
                };
                Some(read_request(function, &pdu[1..]))
            }
            _ => None,
        };
        (found, request)
    });
    let mut response = Vec::<u8>::with_capacity(260);
    measure(&format!("rmodbus 0.13.0 {name}"), bytes.len(), || {
        let mut reference = rmodbus::server::ModbusFrame::new(
            255,
            black_box(bytes),
            rmodbus::ModbusProto::TcpUdp,
            &mut response,
        )
        .with_broadcast_units(&[]);
        let result = reference.parse();
        black_box(&reference);
        result
    });
}

fn main() {
    let normal = [0x15, 1, 0, 0, 0, 6, 255, 3, 0, 4, 0, 1];
    let maximum_coils = [0x15, 1, 0, 0, 0, 6, 255, 1, 248, 48, 7, 208];
    let invalid_quantity = [0x15, 1, 0, 0, 0, 6, 255, 3, 0, 0, 255, 255];
    let mut coalesced = vec![255; 65536];
    coalesced[..normal.len()].copy_from_slice(&normal);
    compare_read_request("holding request", &normal);
    compare_read_request("maximum coil request", &maximum_coils);
    compare_read_request("invalid quantity", &invalid_quantity);
    compare_read_request("partial header", &normal[..6]);
    compare_read_request("oversized length", &[0, 1, 0, 0, 255, 255, 255]);
    compare_read_request("coalesced buffer", &coalesced);
    measure("read one file sub-request", 8, || {
        read_file_request(black_box(&[7, 6, 0, 1, 0, 0, 0, 1]))
    });
    let mut file_maximum = vec![245];
    for _ in 0..35 {
        file_maximum.extend_from_slice(&[6, 0, 1, 0, 0, 0, 2]);
    }
    measure("read maximum file request", file_maximum.len(), || {
        read_file_request(black_box(&file_maximum))
    });
    file_maximum[7] = 255;
    measure("refuse file response size", file_maximum.len(), || {
        read_file_request(black_box(&file_maximum))
    });
    measure("refuse file request count", 9, || {
        read_file_request(black_box(&[8; 9]))
    });
    measure("refuse file request oversized", coalesced.len(), || {
        read_file_request(black_box(&coalesced))
    });
    let mut mask_room = [0; 7];
    measure("emit mask write", 7, || {
        let mut emitter = encode_mask_write(black_box(fictionet_proto_modbus::modbus::MaskWrite {
            address: 4,
            and_mask: 0xF2,
            or_mask: 0x25,
        }))
        .unwrap();
        let result = emitter.emit(black_box(&mut mask_room));
        black_box(&mask_room);
        result
    });
    read_write_cost("read small read/write", &read_write_body(6, 3, 6, 6));
    read_write_cost(
        "read maximum read/write",
        &read_write_body(125, 121, 242, 242),
    );
    read_write_cost(
        "refuse read/write count",
        &read_write_body(125, 121, 240, 240),
    );
    read_write_cost(
        "refuse read/write quantity",
        &read_write_body(u16::MAX, 1, 2, 2),
    );
    read_write_cost("refuse read/write oversized", &[0xFF; 65536]);
    multiple_write_cost(
        "read two register write",
        MultipleWriteFunction::Registers,
        &multiple_body(2, 4, 4),
    );
    multiple_write_cost(
        "read maximum register write",
        MultipleWriteFunction::Registers,
        &multiple_body(123, 246, 246),
    );
    multiple_write_cost(
        "read maximum coil write",
        MultipleWriteFunction::Coils,
        &multiple_body(1968, 246, 246),
    );
    multiple_write_cost(
        "refuse register write byte count",
        MultipleWriteFunction::Registers,
        &multiple_body(123, 245, 245),
    );
    multiple_write_cost(
        "refuse coil write quantity",
        MultipleWriteFunction::Coils,
        &multiple_body(u16::MAX, 0, 0),
    );
    multiple_write_cost(
        "refuse multiple write oversized",
        MultipleWriteFunction::Registers,
        &[0xFF; 65536],
    );
    measure("read mask write", 6, || {
        read_mask_write(black_box(&[0, 4, 0, 0xF2, 0, 0x25]))
    });
    measure("refuse mask write short", 5, || {
        read_mask_write(black_box(&[0xFF; 5]))
    });
    let oversized_mask = [0xFF; 65536];
    measure("refuse mask write oversized", oversized_mask.len(), || {
        read_mask_write(black_box(&oversized_mask))
    });
    diagnostic_cost("read query diagnostic", &[0, 0, 0xAB, 0xCD]);
    diagnostic_cost("read counter diagnostic", &[0, 0x0B, 0, 0]);
    diagnostic_cost("refuse reserved diagnostic", &[0, 5, 0, 0]);
    mei_cost("read CANopen MEI", &[0x0D, 0x12, 0x34]);
    mei_cost("read device identification", &[0x0E, 0x01, 0x00]);
    mei_cost("refuse device identification length", &[0x0E, 0x01]);
    fifo_cost("read FIFO pointer", &[0x04, 0xDE]);
    fifo_cost("refuse short FIFO pointer", &[0x04]);
    empty_request_cost(
        "read exception status request",
        EmptyRequest::ReadExceptionStatus,
        &[],
    );
    empty_request_cost(
        "refuse nonempty request",
        EmptyRequest::ReportServerId,
        &[0],
    );
    single_write_cost(
        "write coil on",
        SingleWriteFunction::Coil,
        &[0x12, 0x34, 0xFF, 0],
    );
    single_write_cost(
        "refuse coil value",
        SingleWriteFunction::Coil,
        &[0x12, 0x34, 0, 1],
    );
    single_write_cost(
        "write register",
        SingleWriteFunction::Register,
        &[0x12, 0x34, 0x56, 0x78],
    );
    let one = ReadRange {
        start: 0,
        quantity: 1,
    };
    response_cost(
        "read normal register reply",
        ReadFunction::HoldingRegisters,
        one,
        &[3, 2, 18, 52],
    );
    response_cost(
        "read normal coil reply",
        ReadFunction::Coils,
        one,
        &[1, 1, 1],
    );
    response_cost(
        "refuse coil reply padding",
        ReadFunction::Coils,
        one,
        &[1, 1, 255],
    );
    response_cost(
        "read busy exception reply",
        ReadFunction::HoldingRegisters,
        one,
        &[131, 6],
    );
    response_cost(
        "refuse file-only exception reply",
        ReadFunction::HoldingRegisters,
        one,
        &[131, 8],
    );
    response_cost(
        "refuse empty reply",
        ReadFunction::HoldingRegisters,
        one,
        &[],
    );
    response_cost(
        "refuse oversized reply",
        ReadFunction::HoldingRegisters,
        one,
        &[255; 65536],
    );
    let read = [0x15, 1, 0, 0, 0, 6, 255, 3, 0, 4, 0, 1];
    let mut maximum = [255; 260];
    maximum[..7].copy_from_slice(&[0x15, 1, 0, 0, 0, 254, 255]);
    let mut trailing = vec![255; 65_536];
    trailing[..read.len()].copy_from_slice(&read);
    frame_cost("read request", &read);
    frame_cost("maximum frame", &maximum);
    frame_cost("large trailing buffer", &trailing);
    frame_cost("partial header", &read[..6]);
    frame_cost("partial payload", &maximum[..259]);
    frame_cost("length zero", &[0, 1, 0, 0, 0, 0, 255]);
    frame_cost("length one", &[0, 1, 0, 0, 0, 1, 255]);
    frame_cost("length maximum integer", &[0, 1, 0, 0, 255, 255, 255]);
    frame_cost("nonzero protocol", &[0, 1, 255, 255, 0, 2, 255, 3]);
    adu_cost("emit read ADU", &read[7..]);
    adu_cost("emit maximum ADU", &maximum[7..]);
    adu_cost("refuse empty ADU", &[]);
    adu_cost("refuse oversized ADU", &trailing);
    exception_cost("emit busy exception", 0x83, 6);
    exception_cost("emit high function exception", 255, 255);
    exception_cost("refuse low exception function", 127, 6);
    read_cost(
        "read holding registers",
        ReadFunction::HoldingRegisters,
        &[0, 4, 0, 1],
    );
    read_cost(
        "read maximum coils",
        ReadFunction::Coils,
        &[248, 48, 7, 208],
    );
    read_cost(
        "read invalid quantity",
        ReadFunction::Coils,
        &[255, 255, 255, 255],
    );
    read_cost(
        "read overflowing address span",
        ReadFunction::Coils,
        &[255, 255, 0, 2],
    );
    read_cost(
        "read short body",
        ReadFunction::HoldingRegisters,
        &[0, 4, 0],
    );
    read_cost(
        "read oversized body",
        ReadFunction::HoldingRegisters,
        &trailing,
    );
    read_emit_cost(
        "emit read holding registers",
        ReadFunction::HoldingRegisters,
        ReadRange {
            start: 4,
            quantity: 1,
        },
    );
    read_emit_cost(
        "emit maximum coil read",
        ReadFunction::Coils,
        ReadRange {
            start: 63536,
            quantity: 2000,
        },
    );
    read_emit_cost(
        "refuse read quantity",
        ReadFunction::HoldingRegisters,
        ReadRange {
            start: 0,
            quantity: u16::MAX,
        },
    );
    read_emit_cost(
        "refuse read address span",
        ReadFunction::Coils,
        ReadRange {
            start: u16::MAX,
            quantity: 2,
        },
    );
}
