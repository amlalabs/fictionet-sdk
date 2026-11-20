//! Modbus TCP framing, request and response readers and encoders on
//! normal, maximal and refused inputs, and request reading against
//! rmodbus. One call reads or writes one frame, request or response.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_codec::emit::Emit;
use fictionet_proto_modbus::modbus::{
    EmptyRequest, Frame, MaskWrite, MultipleWriteFunction, ReadFunction, ReadRange, ReadResponse,
    SingleWriteFunction, encode_adu, encode_exception, encode_mask_write, encode_read, frame,
    read_diagnostic_request, read_empty_request, read_fifo_request, read_file_request,
    read_mask_write, read_mei_request, read_multiple_write, read_read_write, read_request,
    read_response, read_single_write,
};
use std::fmt;
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

/// One input: its name, what the reader or encoder takes besides the
/// bytes, the bytes, and whether it is accepted.
struct Case<P = ()> {
    name: &'static str,
    param: P,
    input: fn() -> Vec<u8>,
    ok: bool,
}

impl<P> fmt::Display for Case<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name)
    }
}

/// A read holding registers request, one register at address 4.
const READ: [u8; 12] = [0x15, 1, 0, 0, 0, 6, 255, 3, 0, 4, 0, 1];

/// The largest ADU: a 254-octet length.
fn maximum() -> Vec<u8> {
    let mut bytes = vec![255; 260];
    bytes[..7].copy_from_slice(&[0x15, 1, 0, 0, 0, 254, 255]);
    bytes
}

/// The read request at the front of a 64 KiB receive buffer.
fn trailing() -> Vec<u8> {
    let mut bytes = vec![255; 65_536];
    bytes[..READ.len()].copy_from_slice(&READ);
    bytes
}

/// The largest file record request: 35 sub-requests.
fn file_maximum() -> Vec<u8> {
    let mut bytes = vec![245];
    for _ in 0..35 {
        bytes.extend_from_slice(&[6, 0, 1, 0, 0, 0, 2]);
    }
    bytes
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

/// Benchmarks a reader that gives a `Result`: checks once that it accepts
/// or refuses the case as named, then that every call agrees.
macro_rules! reads {
    ($bencher:expr, $case:expr, |$param:ident, $bytes:ident| $call:expr) => {{
        let case = $case;
        let input = (case.input)();
        let read = |$param, $bytes: &[u8]| $call;
        assert_eq!(read(case.param, &input).is_ok(), case.ok, "{}", case.name);
        let mut agreed = 0u64;
        let calls = Bench::new($bencher)
            .steady_state()
            .case(case.name)
            .bytes(input.len())
            .run(|| {
                if black_box(read(black_box(case.param), black_box(&input))).is_ok() == case.ok {
                    agreed += 1;
                }
            });
        assert_eq!(agreed, calls, "every call gave the same answer");
    }};
}

/// Benchmarks an encoder that gives `Option<impl Emit>`: checks once that
/// it encodes or refuses the case as named, then that every call wrote as
/// much as the first.
macro_rules! emits {
    ($bencher:expr, $case:expr, $room:expr, $counted:expr, $encode:expr) => {{
        let case = $case;
        let input = (case.input)();
        let mut room = $room;
        let encode = $encode;
        let expected = match encode(case.param, &input) {
            Some(mut emitter) => {
                let (written, done) = emitter.emit(&mut room);
                assert!(done && written > 0, "{} is written whole", case.name);
                written
            }
            None => 0,
        };
        assert_eq!(expected > 0, case.ok, "{}", case.name);
        let mut written = 0usize;
        let calls = Bench::new($bencher)
            .steady_state()
            .case(case.name)
            .bytes($counted(&input))
            .run(|| {
                if let Some(mut emitter) = encode(black_box(case.param), black_box(&input)) {
                    written += emitter.emit(black_box(&mut room)).0;
                }
                black_box(&room);
            });
        assert_eq!(
            written,
            calls as usize * expected,
            "every call wrote the same"
        );
    }};
}

const REQUESTS: &[Case] = &[
    Case {
        name: "holding request",
        param: (),
        input: || READ.to_vec(),
        ok: true,
    },
    Case {
        name: "maximum coil request",
        param: (),
        input: || vec![0x15, 1, 0, 0, 0, 6, 255, 1, 248, 48, 7, 208],
        ok: true,
    },
    Case {
        name: "invalid quantity",
        param: (),
        input: || vec![0x15, 1, 0, 0, 0, 6, 255, 3, 0, 0, 255, 255],
        ok: false,
    },
    Case {
        name: "partial header",
        param: (),
        input: || READ[..6].to_vec(),
        ok: false,
    },
    Case {
        name: "oversized length",
        param: (),
        input: || vec![0, 1, 0, 0, 255, 255, 255],
        ok: false,
    },
    Case {
        name: "coalesced buffer",
        param: (),
        input: trailing,
        ok: true,
    },
];

/// Frames a request and reads it as a primary-table read: whether both
/// succeed.
fn frame_and_read(bytes: &[u8]) -> bool {
    let Frame::Adu { pdu, .. } = frame(bytes) else {
        return false;
    };
    let pdu = &bytes[pdu.start..pdu.end];
    let function = match pdu[0] {
        1 => ReadFunction::Coils,
        2 => ReadFunction::DiscreteInputs,
        3 => ReadFunction::HoldingRegisters,
        4 => ReadFunction::InputRegisters,
        _ => return false,
    };
    read_request(function, &pdu[1..]).is_ok()
}

#[divan::bench(args = REQUESTS)]
fn request(bencher: Bencher, case: &Case) {
    let bytes = (case.input)();
    assert_eq!(frame_and_read(&bytes), case.ok, "{}", case.name);
    let mut agreed = 0u64;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(case.name)
        .bytes(bytes.len())
        .run(|| {
            if black_box(frame_and_read(black_box(&bytes))) == case.ok {
                agreed += 1;
            }
        });
    assert_eq!(agreed, calls, "every call gave the same answer");
}

/// rmodbus 0.13 on the same requests. Its answer is its own: each call
/// must give the answer of the first.
#[divan::bench(args = REQUESTS)]
fn request_rmodbus(bencher: Bencher, case: &Case) {
    let bytes = (case.input)();
    let mut response = Vec::<u8>::with_capacity(260);
    let mut parse = |bytes: &[u8]| {
        let mut reference = rmodbus::server::ModbusFrame::new(
            255,
            bytes,
            rmodbus::ModbusProto::TcpUdp,
            &mut response,
        )
        .with_broadcast_units(&[]);
        let result = reference.parse();
        black_box(&reference);
        result.is_ok()
    };
    let first = parse(&bytes);
    if case.ok {
        assert!(first, "rmodbus reads {}", case.name);
    }
    let mut agreed = 0u64;
    let calls = Bench::new(bencher)
        .case(case.name)
        .bytes(bytes.len())
        .run(|| {
            if parse(black_box(&bytes)) == first {
                agreed += 1;
            }
        });
    assert_eq!(agreed, calls, "every call gave the same answer");
}

const FRAMES: &[Case] = &[
    Case {
        name: "read request",
        param: (),
        input: || READ.to_vec(),
        ok: true,
    },
    Case {
        name: "maximum frame",
        param: (),
        input: maximum,
        ok: true,
    },
    Case {
        name: "large trailing buffer",
        param: (),
        input: trailing,
        ok: true,
    },
    Case {
        name: "partial header",
        param: (),
        input: || READ[..6].to_vec(),
        ok: false,
    },
    Case {
        name: "partial payload",
        param: (),
        input: || maximum()[..259].to_vec(),
        ok: false,
    },
    Case {
        name: "length zero",
        param: (),
        input: || vec![0, 1, 0, 0, 0, 0, 255],
        ok: false,
    },
    Case {
        name: "length one",
        param: (),
        input: || vec![0, 1, 0, 0, 0, 1, 255],
        ok: false,
    },
    Case {
        name: "length maximum integer",
        param: (),
        input: || vec![0, 1, 0, 0, 255, 255, 255],
        ok: false,
    },
    Case {
        name: "nonzero protocol",
        param: (),
        input: || vec![0, 1, 255, 255, 0, 2, 255, 3],
        ok: true,
    },
];

/// Framing alone: `ok` means a whole ADU.
#[divan::bench(args = FRAMES)]
fn framing(bencher: Bencher, case: &Case) {
    let bytes = (case.input)();
    let whole = |bytes: &[u8]| matches!(frame(bytes), Frame::Adu { .. });
    assert_eq!(whole(&bytes), case.ok, "{}", case.name);
    let mut agreed = 0u64;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(case.name)
        .bytes(bytes.len())
        .run(|| {
            if whole(black_box(&bytes)) == case.ok {
                agreed += 1;
            }
        });
    assert_eq!(agreed, calls, "every call gave the same answer");
}

const FILE_REQUESTS: &[Case] = &[
    Case {
        name: "read one file sub-request",
        param: (),
        input: || vec![7, 6, 0, 1, 0, 0, 0, 1],
        ok: true,
    },
    Case {
        name: "read maximum file request",
        param: (),
        input: file_maximum,
        ok: true,
    },
    Case {
        name: "refuse file response size",
        param: (),
        input: || {
            let mut bytes = file_maximum();
            bytes[7] = 255;
            bytes
        },
        ok: false,
    },
    Case {
        name: "refuse file request count",
        param: (),
        input: || vec![8; 9],
        ok: false,
    },
    Case {
        name: "refuse file request oversized",
        param: (),
        input: trailing,
        ok: false,
    },
];

#[divan::bench(args = FILE_REQUESTS)]
fn file_request(bencher: Bencher, case: &Case) {
    reads!(bencher, case, |_p, bytes| read_file_request(bytes));
}

const READ_WRITES: &[Case] = &[
    Case {
        name: "read small read/write",
        param: (),
        input: || read_write_body(6, 3, 6, 6),
        ok: true,
    },
    Case {
        name: "read maximum read/write",
        param: (),
        input: || read_write_body(125, 121, 242, 242),
        ok: true,
    },
    Case {
        name: "refuse read/write count",
        param: (),
        input: || read_write_body(125, 121, 240, 240),
        ok: false,
    },
    Case {
        name: "refuse read/write quantity",
        param: (),
        input: || read_write_body(u16::MAX, 1, 2, 2),
        ok: false,
    },
    Case {
        name: "refuse read/write oversized",
        param: (),
        input: || vec![0xFF; 65_536],
        ok: false,
    },
];

#[divan::bench(args = READ_WRITES)]
fn read_write(bencher: Bencher, case: &Case) {
    reads!(bencher, case, |_p, bytes| read_read_write(bytes));
}

const MULTIPLE_WRITES: &[Case<MultipleWriteFunction>] = &[
    Case {
        name: "read two register write",
        param: MultipleWriteFunction::Registers,
        input: || multiple_body(2, 4, 4),
        ok: true,
    },
    Case {
        name: "read maximum register write",
        param: MultipleWriteFunction::Registers,
        input: || multiple_body(123, 246, 246),
        ok: true,
    },
    Case {
        name: "read maximum coil write",
        param: MultipleWriteFunction::Coils,
        input: || multiple_body(1968, 246, 246),
        ok: true,
    },
    Case {
        name: "refuse register write byte count",
        param: MultipleWriteFunction::Registers,
        input: || multiple_body(123, 245, 245),
        ok: false,
    },
    Case {
        name: "refuse coil write quantity",
        param: MultipleWriteFunction::Coils,
        input: || multiple_body(u16::MAX, 0, 0),
        ok: false,
    },
    Case {
        name: "refuse multiple write oversized",
        param: MultipleWriteFunction::Registers,
        input: || vec![0xFF; 65_536],
        ok: false,
    },
];

#[divan::bench(args = MULTIPLE_WRITES)]
fn multiple_write(bencher: Bencher, case: &Case<MultipleWriteFunction>) {
    reads!(bencher, case, |function, bytes| read_multiple_write(
        function, bytes
    ));
}

const MASK_WRITES: &[Case] = &[
    Case {
        name: "read mask write",
        param: (),
        input: || vec![0, 4, 0, 0xF2, 0, 0x25],
        ok: true,
    },
    Case {
        name: "refuse mask write short",
        param: (),
        input: || vec![0xFF; 5],
        ok: false,
    },
    Case {
        name: "refuse mask write oversized",
        param: (),
        input: || vec![0xFF; 65_536],
        ok: false,
    },
];

#[divan::bench(args = MASK_WRITES)]
fn mask_write(bencher: Bencher, case: &Case) {
    reads!(bencher, case, |_p, bytes| read_mask_write(bytes));
}

const DIAGNOSTICS: &[Case] = &[
    Case {
        name: "read query diagnostic",
        param: (),
        input: || vec![0, 0, 0xAB, 0xCD],
        ok: true,
    },
    Case {
        name: "read counter diagnostic",
        param: (),
        input: || vec![0, 0x0B, 0, 0],
        ok: true,
    },
    Case {
        name: "refuse reserved diagnostic",
        param: (),
        input: || vec![0, 5, 0, 0],
        ok: false,
    },
];

#[divan::bench(args = DIAGNOSTICS)]
fn diagnostic(bencher: Bencher, case: &Case) {
    reads!(bencher, case, |_p, bytes| read_diagnostic_request(bytes));
}

const MEIS: &[Case] = &[
    Case {
        name: "read CANopen MEI",
        param: (),
        input: || vec![0x0D, 0x12, 0x34],
        ok: true,
    },
    Case {
        name: "read device identification",
        param: (),
        input: || vec![0x0E, 0x01, 0x00],
        ok: true,
    },
    Case {
        name: "refuse device identification length",
        param: (),
        input: || vec![0x0E, 0x01],
        ok: false,
    },
];

#[divan::bench(args = MEIS)]
fn mei(bencher: Bencher, case: &Case) {
    reads!(bencher, case, |_p, bytes| read_mei_request(bytes));
}

const FIFOS: &[Case] = &[
    Case {
        name: "read FIFO pointer",
        param: (),
        input: || vec![0x04, 0xDE],
        ok: true,
    },
    Case {
        name: "refuse short FIFO pointer",
        param: (),
        input: || vec![0x04],
        ok: false,
    },
];

#[divan::bench(args = FIFOS)]
fn fifo(bencher: Bencher, case: &Case) {
    reads!(bencher, case, |_p, bytes| read_fifo_request(bytes));
}

const EMPTY_REQUESTS: &[Case<EmptyRequest>] = &[
    Case {
        name: "read exception status request",
        param: EmptyRequest::ReadExceptionStatus,
        input: Vec::new,
        ok: true,
    },
    Case {
        name: "refuse nonempty request",
        param: EmptyRequest::ReportServerId,
        input: || vec![0],
        ok: false,
    },
];

#[divan::bench(args = EMPTY_REQUESTS)]
fn empty_request(bencher: Bencher, case: &Case<EmptyRequest>) {
    reads!(bencher, case, |request, bytes| read_empty_request(
        request, bytes
    ));
}

const SINGLE_WRITES: &[Case<SingleWriteFunction>] = &[
    Case {
        name: "write coil on",
        param: SingleWriteFunction::Coil,
        input: || vec![0x12, 0x34, 0xFF, 0],
        ok: true,
    },
    Case {
        name: "refuse coil value",
        param: SingleWriteFunction::Coil,
        input: || vec![0x12, 0x34, 0, 1],
        ok: false,
    },
    Case {
        name: "write register",
        param: SingleWriteFunction::Register,
        input: || vec![0x12, 0x34, 0x56, 0x78],
        ok: true,
    },
];

#[divan::bench(args = SINGLE_WRITES)]
fn single_write(bencher: Bencher, case: &Case<SingleWriteFunction>) {
    reads!(bencher, case, |function, bytes| read_single_write(
        function, bytes
    ));
}

const ONE: ReadRange = ReadRange {
    start: 0,
    quantity: 1,
};

const RESPONSES: &[Case<ReadFunction>] = &[
    Case {
        name: "read normal register reply",
        param: ReadFunction::HoldingRegisters,
        input: || vec![3, 2, 18, 52],
        ok: true,
    },
    Case {
        name: "read normal coil reply",
        param: ReadFunction::Coils,
        input: || vec![1, 1, 1],
        ok: true,
    },
    Case {
        name: "refuse coil reply padding",
        param: ReadFunction::Coils,
        input: || vec![1, 1, 255],
        ok: false,
    },
    Case {
        name: "read busy exception reply",
        param: ReadFunction::HoldingRegisters,
        input: || vec![131, 6],
        ok: true,
    },
    // [TCP] 4.4.1.3: every exception code is a positive confirmation, the
    // file-only Memory Parity Error included.
    Case {
        name: "read memory parity exception reply",
        param: ReadFunction::HoldingRegisters,
        input: || vec![131, 8],
        ok: true,
    },
    Case {
        name: "refuse empty reply",
        param: ReadFunction::HoldingRegisters,
        input: Vec::new,
        ok: false,
    },
    Case {
        name: "refuse oversized reply",
        param: ReadFunction::HoldingRegisters,
        input: || vec![255; 65_536],
        ok: false,
    },
];

/// Replies to a read of one item at address 0.
#[divan::bench(args = RESPONSES)]
fn response(bencher: Bencher, case: &Case<ReadFunction>) {
    reads!(bencher, case, |function, bytes| read_response(
        function, ONE, bytes
    ));
}

const READ_REQUESTS: &[Case<ReadFunction>] = &[
    Case {
        name: "read holding registers",
        param: ReadFunction::HoldingRegisters,
        input: || vec![0, 4, 0, 1],
        ok: true,
    },
    Case {
        name: "read maximum coils",
        param: ReadFunction::Coils,
        input: || vec![248, 48, 7, 208],
        ok: true,
    },
    Case {
        name: "read invalid quantity",
        param: ReadFunction::Coils,
        input: || vec![255, 255, 255, 255],
        ok: false,
    },
    Case {
        name: "read overflowing address span",
        param: ReadFunction::Coils,
        input: || vec![255, 255, 0, 2],
        ok: false,
    },
    Case {
        name: "read short body",
        param: ReadFunction::HoldingRegisters,
        input: || vec![0, 4, 0],
        ok: false,
    },
    Case {
        name: "read oversized body",
        param: ReadFunction::HoldingRegisters,
        input: trailing,
        ok: false,
    },
];

#[divan::bench(args = READ_REQUESTS)]
fn read(bencher: Bencher, case: &Case<ReadFunction>) {
    reads!(bencher, case, |function, bytes| read_request(
        function, bytes
    ));
}

const ADUS: &[Case] = &[
    Case {
        name: "emit read ADU",
        param: (),
        input: || READ[7..].to_vec(),
        ok: true,
    },
    Case {
        name: "emit maximum ADU",
        param: (),
        input: || maximum()[7..].to_vec(),
        ok: true,
    },
    Case {
        name: "refuse empty ADU",
        param: (),
        input: Vec::new,
        ok: false,
    },
    Case {
        name: "refuse oversized ADU",
        param: (),
        input: trailing,
        ok: false,
    },
];

/// An MBAP header around `pdu`.
fn adu_of((): (), pdu: &[u8]) -> Option<impl Emit + '_> {
    encode_adu(black_box(0x1501), black_box(0), black_box(255), pdu)
}

#[divan::bench(args = ADUS)]
fn adu(bencher: Bencher, case: &Case) {
    emits!(bencher, case, [0; 260], |pdu: &[u8]| pdu.len(), adu_of);
}

const EXCEPTIONS: &[Case<(u8, u8)>] = &[
    Case {
        name: "emit busy exception",
        param: (0x83, 6),
        input: Vec::new,
        ok: true,
    },
    Case {
        name: "emit high function exception",
        param: (255, 255),
        input: Vec::new,
        ok: true,
    },
    Case {
        name: "refuse low exception function",
        param: (127, 6),
        input: Vec::new,
        ok: false,
    },
];

#[divan::bench(args = EXCEPTIONS)]
fn exception(bencher: Bencher, case: &Case<(u8, u8)>) {
    emits!(bencher, case, [0; 2], |_: &[u8]| 2, |pair, _: &[u8]| {
        let (function, code): (u8, u8) = pair;
        encode_exception(function, code)
    });
}

const READ_EMITS: &[Case<(ReadFunction, ReadRange)>] = &[
    Case {
        name: "emit read holding registers",
        param: (
            ReadFunction::HoldingRegisters,
            ReadRange {
                start: 4,
                quantity: 1,
            },
        ),
        input: Vec::new,
        ok: true,
    },
    Case {
        name: "emit maximum coil read",
        param: (
            ReadFunction::Coils,
            ReadRange {
                start: 63536,
                quantity: 2000,
            },
        ),
        input: Vec::new,
        ok: true,
    },
    Case {
        name: "refuse read quantity",
        param: (
            ReadFunction::HoldingRegisters,
            ReadRange {
                start: 0,
                quantity: u16::MAX,
            },
        ),
        input: Vec::new,
        ok: false,
    },
    Case {
        name: "refuse read address span",
        param: (
            ReadFunction::Coils,
            ReadRange {
                start: u16::MAX,
                quantity: 2,
            },
        ),
        input: Vec::new,
        ok: false,
    },
];

#[divan::bench(args = READ_EMITS)]
fn read_emit(bencher: Bencher, case: &Case<(ReadFunction, ReadRange)>) {
    emits!(bencher, case, [0; 5], |_: &[u8]| 5, |pair, _: &[u8]| {
        let (function, range): (ReadFunction, ReadRange) = pair;
        encode_read(function, range)
    });
}

const MASK_EMITS: &[Case<MaskWrite>] = &[Case {
    name: "emit mask write",
    param: MaskWrite {
        address: 4,
        and_mask: 0xF2,
        or_mask: 0x25,
    },
    input: Vec::new,
    ok: true,
}];

#[divan::bench(args = MASK_EMITS)]
fn mask_emit(bencher: Bencher, case: &Case<MaskWrite>) {
    emits!(bencher, case, [0; 7], |_: &[u8]| 7, |write, _: &[u8]| {
        encode_mask_write(write)
    });
}

/// The transaction and unit of the paired client benchmarks.
const TID: u16 = 0x1501;

/// The normal reply ADU to a read of `quantity` holding registers from
/// 0x0100: register `i` holds 0x1000 + `i`.
fn holding_reply(quantity: u16) -> Vec<u8> {
    let mut adu = TID.to_be_bytes().to_vec();
    adu.extend_from_slice(&[0, 0]);
    adu.extend_from_slice(&(3 + 2 * quantity).to_be_bytes());
    adu.extend_from_slice(&[255, 3, (2 * quantity) as u8]);
    for i in 0..quantity {
        adu.extend_from_slice(&(0x1000 + i).to_be_bytes());
    }
    adu
}

/// The sum of the registers in `holding_reply(quantity)`, to check each
/// side's decoded values.
fn holding_sum(quantity: u16) -> u64 {
    (0..quantity).map(|i| u64::from(0x1000 + i)).sum()
}

/// A client's work on a read reply: frame it, check that it answers the
/// pending transaction under protocol 0 [TCP 4.4.1.3], check it against
/// the request, and decode its registers. Gives the number decoded.
fn confirm(adu: &[u8], request: ReadRange, out: &mut [u16; 125]) -> Option<usize> {
    let Frame::Adu { header, pdu, .. } = frame(adu) else {
        return None;
    };
    if header.transaction != TID || header.protocol != 0 {
        return None;
    }
    let pdu = pdu.of(adu)?;
    let Ok(ReadResponse::Normal(values)) =
        read_response(ReadFunction::HoldingRegisters, request, pdu)
    else {
        return None;
    };
    let values = values.of(pdu)?;
    for (slot, word) in out.iter_mut().zip(values.as_chunks::<2>().0) {
        *slot = u16::from_be_bytes(*word);
    }
    Some(values.len() / 2)
}

/// A reply to a read of one register and to the largest read, 125.
const CONFIRMATIONS: &[u16] = &[1, 125];

#[divan::bench(args = CONFIRMATIONS)]
fn confirmation(bencher: Bencher, quantity: u16) {
    let adu = holding_reply(quantity);
    let request = ReadRange {
        start: 0x0100,
        quantity,
    };
    let mut out = [0u16; 125];
    let expected = usize::from(quantity);
    assert_eq!(confirm(&adu, request, &mut out), Some(expected));
    let sum = |out: &[u16; 125]| out[..expected].iter().map(|&v| u64::from(v)).sum::<u64>();
    assert_eq!(sum(&out), holding_sum(quantity));
    let mut decoded = 0usize;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(quantity)
        .bytes(adu.len())
        .run(|| {
            if let Some(n) = confirm(black_box(&adu), black_box(request), black_box(&mut out)) {
                decoded += n;
            }
        });
    assert_eq!(decoded, calls as usize * expected, "every reply decoded");
    assert_eq!(sum(&out), holding_sum(quantity));
}

/// rmodbus 0.13's client on the same replies: `parse_u16` checks the
/// transaction, protocol, unit and function and decodes the registers
/// into a vector kept across calls.
#[divan::bench(args = CONFIRMATIONS)]
fn confirmation_rmodbus(bencher: Bencher, quantity: u16) {
    let adu = holding_reply(quantity);
    let mut request = rmodbus::client::ModbusRequest::new_tcp_udp(255, TID);
    let mut wire = Vec::new();
    request
        .generate_get_holdings(0x0100, quantity, &mut wire)
        .unwrap();
    let mut out: Vec<u16> = Vec::with_capacity(125);
    request.parse_u16(&adu, &mut out).unwrap();
    assert_eq!(out.len(), usize::from(quantity));
    assert_eq!(
        out.iter().map(|&v| u64::from(v)).sum::<u64>(),
        holding_sum(quantity)
    );
    let mut decoded = 0usize;
    let calls = Bench::new(bencher).case(quantity).bytes(adu.len()).run(|| {
        out.clear();
        if black_box(&request)
            .parse_u16(black_box(&adu), black_box(&mut out))
            .is_ok()
        {
            decoded += out.len();
        }
    });
    assert_eq!(decoded, calls as usize * usize::from(quantity));
}

/// A Write Multiple Registers request ADU of `quantity` registers from
/// 0x0100. rmodbus frames MBAP lengths up to 250 only, so the paired
/// case is 120 registers (length 247), not the protocol's 123.
fn register_write(quantity: u16) -> Vec<u8> {
    let mut adu = TID.to_be_bytes().to_vec();
    adu.extend_from_slice(&[0, 0]);
    adu.extend_from_slice(&(7 + 2 * quantity).to_be_bytes());
    adu.extend_from_slice(&[255, 16, 1, 0]);
    adu.extend_from_slice(&quantity.to_be_bytes());
    adu.push((2 * quantity) as u8);
    for i in 0..quantity {
        adu.extend_from_slice(&(0x1000 + i).to_be_bytes());
    }
    adu
}

/// A server's work on a register write: frame it, check protocol 0,
/// read the request, and decode the values it writes. Gives their sum.
fn serve_write(adu: &[u8], out: &mut [u16; 123]) -> Option<u64> {
    let Frame::Adu { header, pdu, .. } = frame(adu) else {
        return None;
    };
    if header.protocol != 0 {
        return None;
    }
    let pdu = pdu.of(adu)?;
    let (&16, data) = pdu.split_first()? else {
        return None;
    };
    let write = read_multiple_write(MultipleWriteFunction::Registers, data).ok()?;
    let values = write.values.of(data)?;
    let mut sum = 0u64;
    for (slot, word) in out.iter_mut().zip(values.as_chunks::<2>().0) {
        *slot = u16::from_be_bytes(*word);
        sum += u64::from(*slot);
    }
    Some(sum)
}

const WRITES: &[u16] = &[2, 120];

#[divan::bench(args = WRITES)]
fn register_write_request(bencher: Bencher, quantity: u16) {
    let adu = register_write(quantity);
    let mut out = [0u16; 123];
    let expected = holding_sum(quantity);
    assert_eq!(serve_write(&adu, &mut out), Some(expected));
    let mut agreed = 0u64;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(quantity)
        .bytes(adu.len())
        .run(|| {
            if serve_write(black_box(&adu), black_box(&mut out)) == Some(expected) {
                agreed += 1;
            }
        });
    assert_eq!(agreed, calls, "every call decoded the same values");
}

/// rmodbus 0.13's server on the same writes. `parse` reads the request;
/// `process_write` stores the values in a register context, which is
/// how rmodbus hands them to the application.
#[divan::bench(args = WRITES)]
fn register_write_request_rmodbus(bencher: Bencher, quantity: u16) {
    use rmodbus::server::context::ModbusContext;
    use rmodbus::server::storage::ModbusStorageSmall;
    let adu = register_write(quantity);
    let mut context = ModbusStorageSmall::new();
    let mut response = Vec::<u8>::with_capacity(260);
    let expected = holding_sum(quantity);
    let serve = |context: &mut ModbusStorageSmall, response: &mut Vec<u8>| {
        response.clear();
        let mut frame = rmodbus::server::ModbusFrame::new(
            255,
            black_box(&adu),
            rmodbus::ModbusProto::TcpUdp,
            response,
        );
        frame.parse().ok()?;
        if frame.error.is_some() {
            return None;
        }
        frame.process_write(context).ok()?;
        Some(())
    };
    let stored = |context: &ModbusStorageSmall| {
        (0..quantity)
            .map(|i| u64::from(context.get_holding(0x0100 + i).unwrap()))
            .sum::<u64>()
    };
    assert_eq!(serve(&mut context, &mut response), Some(()));
    assert_eq!(stored(&context), expected);
    let mut served = 0u64;
    let calls = Bench::new(bencher).case(quantity).bytes(adu.len()).run(|| {
        if serve(black_box(&mut context), &mut response).is_some() {
            served += 1;
        }
    });
    assert_eq!(served, calls, "every write was served");
    assert_eq!(stored(&context), expected);
}
