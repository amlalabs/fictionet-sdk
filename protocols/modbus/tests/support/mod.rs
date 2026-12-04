//! What the Modbus differential tests share: the request decoders behind
//! one function-code dispatch, the refusal each decoder gives in the terms
//! of the application protocol's state diagrams, and MBAP framing.
//!
//! The dispatch is the test's, not the crate's: the crate has one decoder
//! per function and leaves choosing among them to the messaging engine.

#![allow(
    dead_code,
    reason = "each test crate that includes this module uses part of it"
)]

#[path = "../../../../base/codec/tests/drive/mod.rs"]
pub mod drive;

use fictionet_proto_modbus::modbus::{
    DiagnosticRequest, DiagnosticRequestError, EmptyRequest, EmptyRequestError, FifoRequestError,
    FileReadError, Frame, MaskWrite, MaskWriteError, MeiRequest, MeiRequestError, MultipleWrite,
    MultipleWriteError, MultipleWriteFunction, ReadError, ReadFunction, ReadRange, ReadWriteError,
    ReadWriteRegisters, SingleWriteError, SingleWriteFunction, SingleWriteRequest, encode_adu,
    frame, read_diagnostic_request, read_empty_request, read_fifo_request, read_file_request,
    read_mask_write, read_mei_request, read_multiple_write, read_read_write, read_request,
    read_single_write,
};

/// A request the crate decoded, with the data after the function byte it
/// borrows from.
#[derive(Debug)]
pub enum Request {
    Read(ReadFunction, ReadRange),
    Single(SingleWriteRequest),
    Multiple(MultipleWriteFunction, MultipleWrite),
    ReadWrite(ReadWriteRegisters),
    Mask(MaskWrite),
    /// The sub-requests of a Read File Record, by position in the data.
    File(fictionet_codec::parse::Span),
    Fifo(u16),
    Empty(EmptyRequest),
    Diagnostic(DiagnosticRequest),
    Mei(MeiRequest),
}

/// Why a request is refused, named for the check of the application
/// protocol's per-function state diagram that it fails.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The function code has no decoder here (exception 01 on a server).
    NoDecoder,
    /// A reserved diagnostics subfunction or MEI type (exception 01).
    Reserved,
    /// A quantity outside the function's range (exception 03).
    Quantity,
    /// A byte count that disagrees with the quantity or is out of range
    /// (exception 03).
    ByteCount,
    /// A PDU whose length disagrees with its fields (exception 03).
    Length,
    /// A value the function does not allow: a coil value other than
    /// FF00 or 0000, diagnostics data, a Read Device ID code (exception 03).
    Value,
    /// An address span past the 16-bit address space, or a file
    /// reference outside the file (exception 02).
    Address,
    /// A Read File Record whose response would not fit (exception 03).
    ResponseTooLong,
    /// More than 253 bytes of PDU.
    PduTooLong,
    /// No function byte.
    Empty,
}

fn read_function(code: u8) -> Option<ReadFunction> {
    match code {
        1 => Some(ReadFunction::Coils),
        2 => Some(ReadFunction::DiscreteInputs),
        3 => Some(ReadFunction::HoldingRegisters),
        4 => Some(ReadFunction::InputRegisters),
        _ => None,
    }
}

/// Decode a request PDU with the crate's decoder for its function code.
pub fn decode(pdu: &[u8]) -> Result<Request, Refusal> {
    let Some((&code, data)) = pdu.split_first() else {
        return Err(Refusal::Empty);
    };
    if let Some(function) = read_function(code) {
        return read_request(function, data)
            .map(|range| Request::Read(function, range))
            .map_err(|error| match error {
                ReadError::PduTooLong => Refusal::PduTooLong,
                ReadError::LengthMismatch => Refusal::Length,
                ReadError::QuantityOutOfRange => Refusal::Quantity,
                ReadError::AddressOutOfRange => Refusal::Address,
            });
    }
    let single = |function| {
        read_single_write(function, data)
            .map(Request::Single)
            .map_err(|error| match error {
                SingleWriteError::PduTooLong => Refusal::PduTooLong,
                SingleWriteError::LengthMismatch => Refusal::Length,
                SingleWriteError::IllegalCoilValue => Refusal::Value,
            })
    };
    let multiple = |function| {
        read_multiple_write(function, data)
            .map(|write| Request::Multiple(function, write))
            .map_err(|error| match error {
                MultipleWriteError::PduTooLong => Refusal::PduTooLong,
                MultipleWriteError::LengthMismatch => Refusal::Length,
                MultipleWriteError::QuantityOutOfRange => Refusal::Quantity,
                MultipleWriteError::ByteCountMismatch => Refusal::ByteCount,
                MultipleWriteError::AddressOutOfRange => Refusal::Address,
            })
    };
    let empty = |request| {
        read_empty_request(request, data)
            .map(Request::Empty)
            .map_err(|error| match error {
                EmptyRequestError::PduTooLong => Refusal::PduTooLong,
                EmptyRequestError::LengthMismatch => Refusal::Length,
            })
    };
    match code {
        5 => single(SingleWriteFunction::Coil),
        6 => single(SingleWriteFunction::Register),
        7 => empty(EmptyRequest::ReadExceptionStatus),
        8 => read_diagnostic_request(data)
            .map(Request::Diagnostic)
            .map_err(|error| match error {
                DiagnosticRequestError::PduTooLong => Refusal::PduTooLong,
                DiagnosticRequestError::LengthMismatch => Refusal::Length,
                DiagnosticRequestError::ReservedSubfunction => Refusal::Reserved,
                DiagnosticRequestError::IllegalDiagnosticData(_) => Refusal::Value,
            }),
        11 => empty(EmptyRequest::GetCommEventCounter),
        12 => empty(EmptyRequest::GetCommEventLog),
        15 => multiple(MultipleWriteFunction::Coils),
        16 => multiple(MultipleWriteFunction::Registers),
        17 => empty(EmptyRequest::ReportServerId),
        20 => read_file_request(data)
            .map(Request::File)
            .map_err(|error| match error {
                FileReadError::PduTooLong => Refusal::PduTooLong,
                FileReadError::LengthMismatch => Refusal::Length,
                FileReadError::ByteCountOutOfRange => Refusal::ByteCount,
                FileReadError::ResponseTooLong => Refusal::ResponseTooLong,
                FileReadError::AddressOutOfRange => Refusal::Address,
            }),
        22 => read_mask_write(data)
            .map(Request::Mask)
            .map_err(|error| match error {
                MaskWriteError::PduTooLong => Refusal::PduTooLong,
                MaskWriteError::LengthMismatch => Refusal::Length,
            }),
        23 => read_read_write(data)
            .map(Request::ReadWrite)
            .map_err(|error| match error {
                ReadWriteError::PduTooLong => Refusal::PduTooLong,
                ReadWriteError::LengthMismatch => Refusal::Length,
                ReadWriteError::QuantityOutOfRange => Refusal::Quantity,
                ReadWriteError::ByteCountMismatch => Refusal::ByteCount,
                ReadWriteError::AddressOutOfRange => Refusal::Address,
            }),
        24 => read_fifo_request(data)
            .map(Request::Fifo)
            .map_err(|error| match error {
                FifoRequestError::PduTooLong => Refusal::PduTooLong,
                FifoRequestError::LengthMismatch => Refusal::Length,
            }),
        43 => read_mei_request(data)
            .map(Request::Mei)
            .map_err(|error| match error {
                MeiRequestError::PduTooLong => Refusal::PduTooLong,
                MeiRequestError::LengthMismatch | MeiRequestError::DevIdLengthMismatch => {
                    Refusal::Length
                }
                MeiRequestError::IllegalReadDevIdCode => Refusal::Value,
                MeiRequestError::ReservedMeiType => Refusal::Reserved,
            }),
        _ => Err(Refusal::NoDecoder),
    }
}

/// The refusal of a request PDU the crate must refuse.
pub fn refusal(pdu: &[u8]) -> Refusal {
    match decode(pdu) {
        Ok(request) => panic!("{pdu:02X?} was accepted as {request:?}"),
        Err(refusal) => refusal,
    }
}

/// Big endian 16-bit words.
pub fn words(bytes: &[u8]) -> Vec<u16> {
    assert_eq!(bytes.len() % 2, 0, "whole words");
    bytes
        .chunks(2)
        .map(|word| u16::from_be_bytes([word[0], word[1]]))
        .collect()
}

/// The first `quantity` bits of packed bytes, low bit of the first byte
/// first [APP 6.1].
pub fn bits(bytes: &[u8], quantity: usize) -> Vec<bool> {
    (0..quantity)
        .map(|at| bytes[at / 8] >> (at % 8) & 1 == 1)
        .collect()
}

/// An ADU built by the crate's encoder, checked to come out the same in
/// every output room.
pub fn adu(transaction: u16, unit: u8, pdu: &[u8]) -> Vec<u8> {
    drive::same_in_any_room(|| encode_adu(transaction, 0, unit, pdu).unwrap())
}

/// The PDU of the one complete ADU at the head of `stream`, and where the
/// next one starts.
pub fn framed(stream: &[u8]) -> (fictionet_proto_modbus::modbus::Header, &[u8], usize) {
    match frame(stream) {
        Frame::Adu { header, pdu, end } => (header, pdu.of(stream).unwrap(), end),
        other => panic!("{stream:02X?} is not a whole ADU: {other:?}"),
    }
}

/// Every proper prefix of `stream` asks for more bytes: a receiver given
/// the ADU one byte at a time frames nothing early.
pub fn needs_more_until_whole(stream: &[u8]) {
    for cut in 0..stream.len() {
        assert!(
            matches!(frame(&stream[..cut]), Frame::NeedMore),
            "{cut} of {} bytes is not yet an ADU",
            stream.len()
        );
    }
}
