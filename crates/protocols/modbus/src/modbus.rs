//! Modbus application messages and TCP framing, following the Modbus
//! Application Protocol and Messaging on TCP/IP specifications.

use fictionet_codec::emit::{PutArray, PutBytes};
use fictionet_codec::parse::{Seq, Span, byte_at, last_byte, rest};
use fictionet_pz::byteorder::U16;
use fictionet_pz::{FromBytes, Immutable, IntoBytes, KnownLayout, Unaligned};

/// The mandatory Modbus TCP service port.
pub const PORT: u16 = 502;
/// Maximum application PDU length, including its function code.
pub const MAX_PDU: usize = 253;
/// The MBAP header includes the unit identifier.
pub const HEADER_LEN: usize = 7;

/// The MBAP fields, in wire order. Framing preserves the protocol
/// identifier; the messaging engine decides whether to accept it.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Header {
    pub transaction: U16,
    pub protocol: U16,
    pub length: U16,
    pub unit: u8,
}

impl Header {
    /// The header of the four fields.
    #[cfg_attr(not(feature = "small"), inline(always))]
    #[must_use]
    pub const fn new(transaction: u16, protocol: u16, length: u16, unit: u8) -> Self {
        Self {
            transaction: U16::new(transaction),
            protocol: U16::new(protocol),
            length: U16::new(length),
            unit,
        }
    }
}

/// What is at the head of a TCP receive buffer. Payload bytes stay with
/// their owner; a complete frame gives their range and the first unread byte.
#[derive(Clone, Copy, Debug)]
pub enum Frame {
    NeedMore,
    LengthTooSmall(u16),
    LengthTooLarge(u16),
    Adu {
        header: Header,
        pdu: Span,
        end: usize,
    },
}

/// Read one frame, leaving any following ADUs outside the returned span.
/// An impossible length is refused as soon as the seven header bytes exist.
/// A nonzero protocol identifier does not change the stream boundary.
pub fn frame(bytes: &[u8]) -> Frame {
    match Header::read_from_prefix(bytes) {
        Ok((header, _)) => frame_header(header, bytes.len()),
        Err(_) => Frame::NeedMore,
    }
}

/// Finish framing from a complete MBAP header and the receive buffer size.
fn frame_header(header: Header, available: usize) -> Frame {
    let length = header.length.get();
    if length < 2 {
        return Frame::LengthTooSmall(length);
    }
    if length > 254 {
        return Frame::LengthTooLarge(length);
    }
    let end = 6 + length as usize;
    if available < end {
        return Frame::NeedMore;
    }
    Frame::Adu {
        header,
        pdu: Span {
            start: HEADER_LEN,
            end,
        },
        end,
    }
}

/// An MBAP header followed by a borrowed application PDU.
pub type AduEmitter<'a> = Seq<PutArray<HEADER_LEN>, PutBytes<'a>>;

/// Emit one ADU, deriving its Length from the PDU. The caller retains the
/// payload until the emitter finishes. Empty and oversized PDUs are refused.
pub fn encode_adu(transaction: u16, protocol: u16, unit: u8, pdu: &[u8]) -> Option<AduEmitter<'_>> {
    if pdu.is_empty() {
        return None;
    }
    if pdu.len() > MAX_PDU {
        return None;
    }
    let header = Header::new(transaction, protocol, (pdu.len() + 1) as u16, unit);
    Some(Seq::new(
        PutArray::new(header.pz_write()),
        PutBytes::new(pdu),
    ))
}

/// Exception responses carry the response function byte with its high
/// bit set, followed by the exception code. The messaging engine
/// chooses the code from the actual service outcome.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct ExceptionPdu {
    pub function: u8,
    pub code: u8,
}

/// The two bytes of an exception response.
pub type ExceptionEmitter = PutArray<2>;

/// Emit an exception PDU, including for a rejected request whose function
/// byte already had its high bit set. Response function bytes without the
/// high bit are refused; exception-code policy belongs to the engine.
pub fn encode_exception(function: u8, code: u8) -> Option<ExceptionEmitter> {
    if function < 128 {
        return None;
    }
    let pdu = ExceptionPdu { function, code };
    Some(PutArray::new(pdu.pz_write()))
}

/// The four functions whose request is a start address and a quantity.
#[derive(Clone, Copy, Debug)]
pub enum ReadFunction {
    Coils,
    DiscreteInputs,
    HoldingRegisters,
    InputRegisters,
}

#[derive(Clone, Copy, Debug)]
pub enum SingleWriteFunction {
    Coil,
    Register,
}

#[derive(Clone, Copy, Debug)]
pub enum SingleWriteRequest {
    Coil { address: u16, on: bool },
    Register { address: u16, value: u16 },
}

#[derive(Clone, Copy, Debug)]
pub enum SingleWriteError {
    PduTooLong,
    LengthMismatch,
    IllegalCoilValue,
}

/// Decode the four data bytes of function 05 or 06.
pub fn read_single_write(
    function: SingleWriteFunction,
    data: &[u8],
) -> Result<SingleWriteRequest, SingleWriteError> {
    if data.len() > MAX_PDU - 1 {
        return Err(SingleWriteError::PduTooLong);
    }
    if data.len() != 4 {
        return Err(SingleWriteError::LengthMismatch);
    }
    match ReadRange::read_from_prefix(data) {
        Ok((write, _)) => {
            let address = write.start.get();
            let value = write.quantity.get();
            match function {
                SingleWriteFunction::Coil => {
                    if value == 0xFF00 {
                        Ok(SingleWriteRequest::Coil { address, on: true })
                    } else if value == 0 {
                        Ok(SingleWriteRequest::Coil { address, on: false })
                    } else {
                        Err(SingleWriteError::IllegalCoilValue)
                    }
                }
                SingleWriteFunction::Register => {
                    Ok(SingleWriteRequest::Register { address, value })
                }
            }
        }
        Err(_) => Err(SingleWriteError::LengthMismatch),
    }
}

/// Mask Write Register data, in the order defined by the application protocol.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct MaskWrite {
    pub address: U16,
    pub and_mask: U16,
    pub or_mask: U16,
}

impl MaskWrite {
    /// The mask write of the three words.
    #[cfg_attr(not(feature = "small"), inline(always))]
    #[must_use]
    pub const fn new(address: u16, and_mask: u16, or_mask: u16) -> Self {
        Self {
            address: U16::new(address),
            and_mask: U16::new(and_mask),
            or_mask: U16::new(or_mask),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum MaskWriteError {
    PduTooLong,
    LengthMismatch,
}

/// Decode the six data bytes of Mask Write Register.
pub fn read_mask_write(data: &[u8]) -> Result<MaskWrite, MaskWriteError> {
    if data.len() > MAX_PDU - 1 {
        return Err(MaskWriteError::PduTooLong);
    }
    if data.len() != 6 {
        return Err(MaskWriteError::LengthMismatch);
    }
    match MaskWrite::read_from_prefix(data) {
        Ok((write, _)) => Ok(write),
        Err(_) => Err(MaskWriteError::LengthMismatch),
    }
}

/// The mask-write function byte and its three fixed-width fields.
pub type MaskWriteEmitter = PutArray<7>;

/// Emit a Mask Write Register request or its normal echo response.
pub fn encode_mask_write(write: MaskWrite) -> Option<MaskWriteEmitter> {
    let [a1, a0, n1, n0, o1, o0] = write.pz_write();
    Some(PutArray::new([22, a1, a0, n1, n0, o1, o0]))
}

/// One Read File Record sub-request, before device-map checks.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct FileReadSub {
    pub reference: u8,
    pub file: U16,
    pub record: U16,
    pub quantity: U16,
}

/// The octets of one sub-request.
const FILE_READ_SUB_LEN: usize = 7;

#[derive(Clone, Copy, Debug)]
pub enum FileReadError {
    PduTooLong,
    LengthMismatch,
    ByteCountOutOfRange,
    ResponseTooLong,
    AddressOutOfRange,
}

/// The checks of the sub-requests, each visited once, in order. Address
/// errors remain deferred until every response-size check has completed.
struct FileReadScan {
    response_left: u16,
    response_too_long: bool,
    address_ok: bool,
}

impl FileReadScan {
    fn account(&mut self, sub: FileReadSub) {
        let file = sub.file.get();
        let record = sub.record.get();
        let quantity = sub.quantity.get();
        let response = 2 + 2 * quantity as u32;
        if response > self.response_left as u32 {
            self.response_too_long = true;
        } else {
            self.response_left -= response as u16;
        }
        self.address_ok = self.address_ok
            & (sub.reference == 6)
            & (file != 0)
            & (record <= 9999)
            & (record as u32 + quantity as u32 <= 10000);
    }
}

/// Decode function 20 data, retaining the sub-requests by position.
/// Response-size refusal precedes static file-address refusal, as in the
/// application protocol. No sub-request list or register data is copied.
pub fn read_file_request(data: &[u8]) -> Result<Span, FileReadError> {
    if data.len() > MAX_PDU - 1 {
        return Err(FileReadError::PduTooLong);
    }
    let count = match byte_at(data, 0) {
        Some(count) => count,
        None => return Err(FileReadError::LengthMismatch),
    };
    if count < 7 {
        return Err(FileReadError::ByteCountOutOfRange);
    }
    if count > 245 {
        return Err(FileReadError::ByteCountOutOfRange);
    }
    if data.len() != 1 + count as usize {
        return Err(FileReadError::LengthMismatch);
    }
    if count % 7 != 0 {
        return Err(FileReadError::ByteCountOutOfRange);
    }
    let mut scan = FileReadScan {
        response_left: 245,
        response_too_long: false,
        address_ok: true,
    };
    // The byte count is a multiple of seven, so each read below holds a
    // whole sub-request.
    let mut at = 1;
    let mut whole = true;
    while whole && at < data.len() {
        match FileReadSub::read_from_prefix(rest(data, at)) {
            Ok((sub, _)) => {
                scan.account(sub);
                at += FILE_READ_SUB_LEN;
            }
            Err(_) => whole = false,
        }
    }
    if !whole {
        return Err(FileReadError::LengthMismatch);
    }
    if scan.response_too_long {
        return Err(FileReadError::ResponseTooLong);
    }
    if !scan.address_ok {
        return Err(FileReadError::AddressOutOfRange);
    }
    Ok(Span {
        start: 1,
        end: data.len(),
    })
}

#[derive(Clone, Copy, Debug)]
pub enum EmptyRequest {
    ReadExceptionStatus,
    GetCommEventCounter,
    GetCommEventLog,
    ReportServerId,
}

#[derive(Clone, Copy, Debug)]
pub enum EmptyRequestError {
    PduTooLong,
    LengthMismatch,
}

/// Decode a request that has no data after its function byte.
pub fn read_empty_request(
    request: EmptyRequest,
    data: &[u8],
) -> Result<EmptyRequest, EmptyRequestError> {
    if data.len() > MAX_PDU - 1 {
        return Err(EmptyRequestError::PduTooLong);
    }
    if !data.is_empty() {
        return Err(EmptyRequestError::LengthMismatch);
    }
    Ok(request)
}

#[derive(Clone, Copy, Debug)]
pub enum FifoRequestError {
    PduTooLong,
    LengthMismatch,
}

/// Decode the big endian pointer in a FIFO queue request.
pub fn read_fifo_request(data: &[u8]) -> Result<u16, FifoRequestError> {
    if data.len() > MAX_PDU - 1 {
        return Err(FifoRequestError::PduTooLong);
    }
    if data.len() != 2 {
        return Err(FifoRequestError::LengthMismatch);
    }
    match fictionet_pz::split::<2>(data) {
        Some((pointer, _)) => Ok(U16(*pointer).get()),
        None => Err(FifoRequestError::LengthMismatch),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeviceIdCode {
    Basic,
    Regular,
    Extended,
    Specific,
}

#[derive(Clone, Copy, Debug)]
pub enum MeiRequest {
    Canopen { payload: Span },
    DeviceId { code: DeviceIdCode, object_id: u8 },
}

#[derive(Clone, Copy, Debug)]
pub enum MeiRequestError {
    PduTooLong,
    LengthMismatch,
    DevIdLengthMismatch,
    IllegalReadDevIdCode,
    ReservedMeiType,
}

/// Decode data after the MEI function byte. The CANopen payload span is
/// relative to this data slice.
pub fn read_mei_request(data: &[u8]) -> Result<MeiRequest, MeiRequestError> {
    if data.len() > MAX_PDU - 1 {
        return Err(MeiRequestError::PduTooLong);
    }
    let mei = match byte_at(data, 0) {
        Some(mei) => mei,
        None => return Err(MeiRequestError::LengthMismatch),
    };
    if mei == 0x0D {
        return Ok(MeiRequest::Canopen {
            payload: Span {
                start: 1,
                end: data.len(),
            },
        });
    }
    if mei == 0x0E {
        if data.len() != 3 {
            return Err(MeiRequestError::DevIdLengthMismatch);
        }
        let code = match byte_at(data, 1) {
            Some(code) => code,
            None => return Err(MeiRequestError::DevIdLengthMismatch),
        };
        let object_id = match byte_at(data, 2) {
            Some(object_id) => object_id,
            None => return Err(MeiRequestError::DevIdLengthMismatch),
        };
        let code = match code {
            1 => DeviceIdCode::Basic,
            2 => DeviceIdCode::Regular,
            3 => DeviceIdCode::Extended,
            4 => DeviceIdCode::Specific,
            _ => return Err(MeiRequestError::IllegalReadDevIdCode),
        };
        return Ok(MeiRequest::DeviceId { code, object_id });
    }
    Err(MeiRequestError::ReservedMeiType)
}

#[derive(Clone, Copy, Debug)]
pub enum DiagnosticCounter {
    BusMessage,
    BusCommunicationError,
    BusExceptionError,
    ServerMessage,
    ServerNoResponse,
    ServerNak,
    ServerBusy,
    BusCharacterOverrun,
}

#[derive(Clone, Copy, Debug)]
pub enum DiagnosticSubfunction {
    ReturnQueryData,
    RestartCommunications,
    ReturnDiagnosticRegister,
    ChangeAsciiInputDelimiter,
    ForceListenOnly,
    ClearCountersAndDiagnosticRegister,
    Counter(DiagnosticCounter),
    ClearOverrunCounterAndFlag,
}

#[derive(Clone, Copy, Debug)]
pub enum DiagnosticRequest {
    ReturnQueryData(Span),
    RestartCommunications { clear_log: bool },
    ReturnDiagnosticRegister,
    ChangeAsciiInputDelimiter { character: u8 },
    ForceListenOnly,
    ClearCountersAndDiagnosticRegister,
    Counter(DiagnosticCounter),
    ClearOverrunCounterAndFlag,
}

#[derive(Clone, Copy, Debug)]
pub enum DiagnosticRequestError {
    PduTooLong,
    LengthMismatch,
    ReservedSubfunction,
    IllegalDiagnosticData(DiagnosticSubfunction),
}

fn diagnostic_subfunction(code: u16) -> Option<DiagnosticSubfunction> {
    match code {
        0 => Some(DiagnosticSubfunction::ReturnQueryData),
        1 => Some(DiagnosticSubfunction::RestartCommunications),
        2 => Some(DiagnosticSubfunction::ReturnDiagnosticRegister),
        3 => Some(DiagnosticSubfunction::ChangeAsciiInputDelimiter),
        4 => Some(DiagnosticSubfunction::ForceListenOnly),
        10 => Some(DiagnosticSubfunction::ClearCountersAndDiagnosticRegister),
        11 => Some(DiagnosticSubfunction::Counter(
            DiagnosticCounter::BusMessage,
        )),
        12 => Some(DiagnosticSubfunction::Counter(
            DiagnosticCounter::BusCommunicationError,
        )),
        13 => Some(DiagnosticSubfunction::Counter(
            DiagnosticCounter::BusExceptionError,
        )),
        14 => Some(DiagnosticSubfunction::Counter(
            DiagnosticCounter::ServerMessage,
        )),
        15 => Some(DiagnosticSubfunction::Counter(
            DiagnosticCounter::ServerNoResponse,
        )),
        16 => Some(DiagnosticSubfunction::Counter(DiagnosticCounter::ServerNak)),
        17 => Some(DiagnosticSubfunction::Counter(
            DiagnosticCounter::ServerBusy,
        )),
        18 => Some(DiagnosticSubfunction::Counter(
            DiagnosticCounter::BusCharacterOverrun,
        )),
        20 => Some(DiagnosticSubfunction::ClearOverrunCounterAndFlag),
        _ => None,
    }
}

fn diagnostic_data(
    sub: DiagnosticSubfunction,
    data: &[u8],
    end: usize,
) -> Result<DiagnosticRequest, DiagnosticRequestError> {
    if let DiagnosticSubfunction::ReturnQueryData = sub {
        if data.len().is_multiple_of(2) {
            return Ok(DiagnosticRequest::ReturnQueryData(Span { start: 2, end }));
        }
        return Err(DiagnosticRequestError::IllegalDiagnosticData(sub));
    }
    if data.len() != 2 {
        return Err(DiagnosticRequestError::IllegalDiagnosticData(sub));
    }
    let first = match byte_at(data, 0) {
        Some(first) => first,
        None => return Err(DiagnosticRequestError::IllegalDiagnosticData(sub)),
    };
    let second = match byte_at(data, 1) {
        Some(second) => second,
        None => return Err(DiagnosticRequestError::IllegalDiagnosticData(sub)),
    };
    match sub {
        DiagnosticSubfunction::RestartCommunications => {
            if first == 0 && second == 0 {
                Ok(DiagnosticRequest::RestartCommunications { clear_log: false })
            } else if first == 0xFF && second == 0 {
                Ok(DiagnosticRequest::RestartCommunications { clear_log: true })
            } else {
                Err(DiagnosticRequestError::IllegalDiagnosticData(sub))
            }
        }
        DiagnosticSubfunction::ChangeAsciiInputDelimiter => {
            if second == 0 {
                Ok(DiagnosticRequest::ChangeAsciiInputDelimiter { character: first })
            } else {
                Err(DiagnosticRequestError::IllegalDiagnosticData(sub))
            }
        }
        _ => {
            if first != 0 || second != 0 {
                return Err(DiagnosticRequestError::IllegalDiagnosticData(sub));
            }
            match sub {
                DiagnosticSubfunction::ReturnDiagnosticRegister => {
                    Ok(DiagnosticRequest::ReturnDiagnosticRegister)
                }
                DiagnosticSubfunction::ForceListenOnly => Ok(DiagnosticRequest::ForceListenOnly),
                DiagnosticSubfunction::ClearCountersAndDiagnosticRegister => {
                    Ok(DiagnosticRequest::ClearCountersAndDiagnosticRegister)
                }
                DiagnosticSubfunction::Counter(counter) => Ok(DiagnosticRequest::Counter(counter)),
                DiagnosticSubfunction::ClearOverrunCounterAndFlag => {
                    Ok(DiagnosticRequest::ClearOverrunCounterAndFlag)
                }
                _ => Err(DiagnosticRequestError::IllegalDiagnosticData(sub)),
            }
        }
    }
}

/// Decode data after the diagnostics function byte. Query payload spans are
/// relative to this data slice.
pub fn read_diagnostic_request(data: &[u8]) -> Result<DiagnosticRequest, DiagnosticRequestError> {
    if data.len() > MAX_PDU - 1 {
        return Err(DiagnosticRequestError::PduTooLong);
    }
    if data.len() < 2 {
        return Err(DiagnosticRequestError::LengthMismatch);
    }
    let code = match fictionet_pz::split::<2>(data) {
        Some((code, _)) => U16(*code).get(),
        None => return Err(DiagnosticRequestError::LengthMismatch),
    };
    let sub = match diagnostic_subfunction(code) {
        Some(sub) => sub,
        None => return Err(DiagnosticRequestError::ReservedSubfunction),
    };
    diagnostic_data(sub, rest(data, 2), data.len())
}

/// Data after the function byte in a primary-table read request.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct ReadRange {
    pub start: U16,
    pub quantity: U16,
}

impl ReadRange {
    /// The range of the start address and quantity.
    #[cfg_attr(not(feature = "small"), inline(always))]
    #[must_use]
    pub const fn new(start: u16, quantity: u16) -> Self {
        Self {
            start: U16::new(start),
            quantity: U16::new(quantity),
        }
    }
}

/// Device-independent rejection of a primary-table read request. The
/// application still checks whether the addressed items exist.
#[derive(Clone, Copy, Debug)]
pub enum ReadError {
    PduTooLong,
    LengthMismatch,
    QuantityOutOfRange,
    AddressOutOfRange,
}

/// Decode data after a read function byte. Quantities are checked before
/// addresses, as required by the function diagrams.
pub fn read_request(function: ReadFunction, data: &[u8]) -> Result<ReadRange, ReadError> {
    if data.len() > MAX_PDU - 1 {
        return Err(ReadError::PduTooLong);
    }
    if data.len() != 4 {
        return Err(ReadError::LengthMismatch);
    }
    match ReadRange::read_from_prefix(data) {
        Ok((range, _)) => validate_read(function, range),
        Err(_) => Err(ReadError::LengthMismatch),
    }
}

fn read_limit(function: ReadFunction) -> u16 {
    match function {
        ReadFunction::Coils => 2000,
        ReadFunction::DiscreteInputs => 2000,
        ReadFunction::HoldingRegisters => 125,
        ReadFunction::InputRegisters => 125,
    }
}

fn validate_read(function: ReadFunction, range: ReadRange) -> Result<ReadRange, ReadError> {
    let max = read_limit(function);
    let start = range.start.get();
    let quantity = range.quantity.get();
    if quantity == 0 {
        return Err(ReadError::QuantityOutOfRange);
    }
    if quantity > max {
        return Err(ReadError::QuantityOutOfRange);
    }
    if start as u32 + quantity as u32 > 65536 {
        return Err(ReadError::AddressOutOfRange);
    }
    Ok(range)
}

fn read_code(function: ReadFunction) -> u8 {
    match function {
        ReadFunction::Coils => 1,
        ReadFunction::DiscreteInputs => 2,
        ReadFunction::HoldingRegisters => 3,
        ReadFunction::InputRegisters => 4,
    }
}

/// The two functions that write a run of values from a start address.
#[derive(Clone, Copy, Debug)]
pub enum MultipleWriteFunction {
    Coils,
    Registers,
}

/// Write Multiple Coils or Registers data. The values stay in the input:
/// `values` is their range in the data after the function byte, packed
/// bits for coils and big endian words for registers.
#[derive(Clone, Copy, Debug)]
pub struct MultipleWrite {
    pub start: u16,
    pub quantity: u16,
    pub values: Span,
}

#[derive(Clone, Copy, Debug)]
pub enum MultipleWriteError {
    PduTooLong,
    LengthMismatch,
    QuantityOutOfRange,
    ByteCountMismatch,
    AddressOutOfRange,
}

fn multiple_limit(function: MultipleWriteFunction) -> u16 {
    match function {
        MultipleWriteFunction::Coils => 1968,
        MultipleWriteFunction::Registers => 123,
    }
}

fn multiple_bytes(function: MultipleWriteFunction, quantity: u16) -> usize {
    match function {
        MultipleWriteFunction::Coils => (quantity as usize).div_ceil(8),
        MultipleWriteFunction::Registers => quantity as usize * 2,
    }
}

/// Decode data after function 15 or 16: start address, quantity, byte
/// count, values. The checks run in the order of the function diagrams:
/// quantity, byte count, length, then the address span.
pub fn read_multiple_write(
    function: MultipleWriteFunction,
    data: &[u8],
) -> Result<MultipleWrite, MultipleWriteError> {
    if data.len() > MAX_PDU - 1 {
        return Err(MultipleWriteError::PduTooLong);
    }
    let count = match byte_at(data, 4) {
        Some(count) => count,
        None => return Err(MultipleWriteError::LengthMismatch),
    };
    let range = match read_range(data) {
        Some(range) => range,
        None => return Err(MultipleWriteError::LengthMismatch),
    };
    let start = range.start.get();
    let quantity = range.quantity.get();
    if quantity == 0 {
        return Err(MultipleWriteError::QuantityOutOfRange);
    }
    if quantity > multiple_limit(function) {
        return Err(MultipleWriteError::QuantityOutOfRange);
    }
    if count as usize != multiple_bytes(function, quantity) {
        return Err(MultipleWriteError::ByteCountMismatch);
    }
    if data.len() != 5 + count as usize {
        return Err(MultipleWriteError::LengthMismatch);
    }
    if start as u32 + quantity as u32 > 65536 {
        return Err(MultipleWriteError::AddressOutOfRange);
    }
    Ok(MultipleWrite {
        start,
        quantity,
        values: Span {
            start: 5,
            end: data.len(),
        },
    })
}

/// The big endian address and quantity in the first four bytes of `data`;
/// `None` when there are fewer.
fn read_range(data: &[u8]) -> Option<ReadRange> {
    match ReadRange::read_from_prefix(data) {
        Ok((range, _)) => Some(range),
        Err(_) => None,
    }
}

/// Read/Write Multiple Registers data. `values` is the range of the
/// written words in the data after the function byte.
#[derive(Clone, Copy, Debug)]
pub struct ReadWriteRegisters {
    pub read: ReadRange,
    pub write: ReadRange,
    pub values: Span,
}

#[derive(Clone, Copy, Debug)]
pub enum ReadWriteError {
    PduTooLong,
    LengthMismatch,
    QuantityOutOfRange,
    ByteCountMismatch,
    AddressOutOfRange,
}

/// Decode data after function 23: read range, write range, byte count,
/// written words. Read quantity 1-125, write quantity 1-121, then byte
/// count, length and both address spans, in the diagram's order.
pub fn read_read_write(data: &[u8]) -> Result<ReadWriteRegisters, ReadWriteError> {
    if data.len() > MAX_PDU - 1 {
        return Err(ReadWriteError::PduTooLong);
    }
    let count = match byte_at(data, 8) {
        Some(count) => count,
        None => return Err(ReadWriteError::LengthMismatch),
    };
    let read = match read_range(data) {
        Some(read) => read,
        None => return Err(ReadWriteError::LengthMismatch),
    };
    let write = match read_range(rest(data, 4)) {
        Some(write) => write,
        None => return Err(ReadWriteError::LengthMismatch),
    };
    let read_start = read.start.get();
    let read_quantity = read.quantity.get();
    let write_start = write.start.get();
    let write_quantity = write.quantity.get();
    if read_quantity == 0 {
        return Err(ReadWriteError::QuantityOutOfRange);
    }
    if read_quantity > 125 {
        return Err(ReadWriteError::QuantityOutOfRange);
    }
    if write_quantity == 0 {
        return Err(ReadWriteError::QuantityOutOfRange);
    }
    if write_quantity > 121 {
        return Err(ReadWriteError::QuantityOutOfRange);
    }
    if count as usize != write_quantity as usize * 2 {
        return Err(ReadWriteError::ByteCountMismatch);
    }
    if data.len() != 9 + count as usize {
        return Err(ReadWriteError::LengthMismatch);
    }
    if read_start as u32 + read_quantity as u32 > 65536 {
        return Err(ReadWriteError::AddressOutOfRange);
    }
    if write_start as u32 + write_quantity as u32 > 65536 {
        return Err(ReadWriteError::AddressOutOfRange);
    }
    Ok(ReadWriteRegisters {
        read,
        write,
        values: Span {
            start: 9,
            end: data.len(),
        },
    })
}

/// A read function byte followed by its start address and quantity.
pub type ReadEmitter = PutArray<5>;

/// Emit a primary-table read PDU. Invalid quantities and address spans
/// produce no bytes, using the same checks as the request decoder.
pub fn encode_read(function: ReadFunction, range: ReadRange) -> Option<ReadEmitter> {
    let range = match validate_read(function, range) {
        Ok(range) => range,
        Err(_) => return None,
    };
    let code = read_code(function);
    let [s1, s0, q1, q0] = range.pz_write();
    Some(PutArray::new([code, s1, s0, q1, q0]))
}

/// A read reply borrows its packed bits or register bytes by position.
/// The original request supplies the function and number of values.
#[derive(Clone, Copy, Debug)]
pub enum ReadResponse {
    Normal(Span),
    Exception { function: u8, code: u8 },
}

/// Request-relative validation failures for primary-table read replies.
#[derive(Clone, Copy, Debug)]
pub enum ResponseError {
    InvalidRequest,
    PduTooLong,
    UnexpectedFunctionCode,
    LengthMismatch,
    ByteCountMismatch,
    PaddingNotZero,
    BadExceptionCode,
}

fn read_bytes(function: ReadFunction, quantity: u16) -> usize {
    match function {
        ReadFunction::Coils => (quantity as usize).div_ceil(8),
        ReadFunction::DiscreteInputs => (quantity as usize).div_ceil(8),
        ReadFunction::HoldingRegisters => quantity as usize * 2,
        ReadFunction::InputRegisters => quantity as usize * 2,
    }
}

/// The exception codes a server may give a read of a primary table: the
/// codes of the Error rows of \[APP\] 6.1 to 6.4 (01 to 04), Server Device
/// Busy (\[TCP\] 4.4.2.2) and the two gateway codes (\[APP\] 7). Acknowledge
/// goes with programming commands and Memory Parity Error with the file
/// functions, so neither answers a read. Every other value is outside the
/// table of \[APP\] 7, which \[APP\] 4.1 makes part of the exception PDU.
fn read_exception_code(code: u8) -> bool {
    if code == 0 {
        return false;
    }
    if code <= 4 {
        return true;
    }
    (code == 6) | (code == 10) | (code == 11)
}

fn read_padding(function: ReadFunction, quantity: u16, bytes: &[u8]) -> bool {
    match function {
        ReadFunction::HoldingRegisters => return true,
        ReadFunction::InputRegisters => return true,
        _ => {}
    }
    let used = quantity % 8;
    if used == 0 {
        return true;
    }
    match last_byte(bytes) {
        Some(last) => last >> used == 0,
        None => true,
    }
}

fn read_normal(
    function: ReadFunction,
    quantity: u16,
    bytes: &[u8],
) -> Result<ReadResponse, ResponseError> {
    let count = match byte_at(bytes, 1) {
        Some(count) => count,
        None => return Err(ResponseError::LengthMismatch),
    };
    if count as usize != read_bytes(function, quantity) {
        return Err(ResponseError::ByteCountMismatch);
    }
    if bytes.len() != 2 + count as usize {
        return Err(ResponseError::LengthMismatch);
    }
    if !read_padding(function, quantity, bytes) {
        return Err(ResponseError::PaddingNotZero);
    }
    Ok(ReadResponse::Normal(Span {
        start: 2,
        end: bytes.len(),
    }))
}

/// Decode a complete read response PDU against the request it answers.
/// Invalid requests are rejected before inspecting a response. Exception
/// replies must match the function, be exactly two bytes and carry a code a
/// server may give a read (\[APP\] 4.1, 7). Any other reply has an incorrect
/// format, a negative confirmation (\[TCP\] 4.4.1.3).
pub fn read_response(
    function: ReadFunction,
    request: ReadRange,
    bytes: &[u8],
) -> Result<ReadResponse, ResponseError> {
    let Ok(_) = validate_read(function, request) else {
        return Err(ResponseError::InvalidRequest);
    };
    let code = match byte_at(bytes, 0) {
        Some(code) => code,
        None => return Err(ResponseError::LengthMismatch),
    };
    if bytes.len() > MAX_PDU {
        return Err(ResponseError::PduTooLong);
    }
    let expected = read_code(function);
    if code == expected {
        return read_normal(function, request.quantity.get(), bytes);
    }
    if code != expected + 128 {
        return Err(ResponseError::UnexpectedFunctionCode);
    }
    if bytes.len() != 2 {
        return Err(ResponseError::LengthMismatch);
    }
    match byte_at(bytes, 1) {
        Some(exception) => {
            if read_exception_code(exception) {
                Ok(ReadResponse::Exception {
                    function: code,
                    code: exception,
                })
            } else {
                Err(ResponseError::BadExceptionCode)
            }
        }
        None => Err(ResponseError::LengthMismatch),
    }
}

#[derive(Clone, Copy, Debug)]
pub enum FileWriteError {
    PduTooLong,
    LengthMismatch,
    ByteCountOutOfRange,
    AddressOutOfRange,
}

/// The static address check of one file sub-request whose record length
/// is `sub.quantity` registers: reference type 6, a nonzero file number,
/// and records 0-9999 (\[APP\] 6.14, 6.15).
const fn file_address_ok(sub: FileReadSub) -> bool {
    let file = sub.file.get();
    let record = sub.record.get();
    let length = sub.quantity.get();
    (sub.reference == 6) & (file != 0) & (record <= 9999) & (record as u32 + length as u32 <= 10000)
}

/// Decode function 21 data: the byte count, then sub-requests of a
/// seven-byte head (reference type, file number, record number, record
/// length, laid out as a read sub-request) and the record's registers.
/// The written registers stay in the input; the span is the sub-requests.
pub fn read_file_write(data: &[u8]) -> Result<Span, FileWriteError> {
    if data.len() > MAX_PDU - 1 {
        return Err(FileWriteError::PduTooLong);
    }
    let count = match byte_at(data, 0) {
        Some(count) => count,
        None => return Err(FileWriteError::LengthMismatch),
    };
    if count < 9 {
        return Err(FileWriteError::ByteCountOutOfRange);
    }
    if count > 251 {
        return Err(FileWriteError::ByteCountOutOfRange);
    }
    if data.len() != 1 + count as usize {
        return Err(FileWriteError::LengthMismatch);
    }
    let mut at = 1;
    let mut whole = true;
    let mut address_ok = true;
    while whole && at < data.len() {
        match FileReadSub::read_from_prefix(rest(data, at)) {
            Ok((sub, _)) => {
                let end = at + FILE_READ_SUB_LEN + 2 * sub.quantity.get() as usize;
                if end > data.len() {
                    whole = false;
                } else {
                    address_ok &= file_address_ok(sub);
                    at = end;
                }
            }
            Err(_) => whole = false,
        }
    }
    if !whole {
        return Err(FileWriteError::LengthMismatch);
    }
    if !address_ok {
        return Err(FileWriteError::AddressOutOfRange);
    }
    Ok(Span {
        start: 1,
        end: data.len(),
    })
}

/// A request PDU, read by its function code (\[APP\] 4.1, 5, 6). The data
/// stays in the PDU: every span is a range of the bytes after the function
/// code.
#[derive(Clone, Copy, Debug)]
pub enum Request {
    Read {
        function: ReadFunction,
        range: ReadRange,
    },
    SingleWrite(SingleWriteRequest),
    Empty(EmptyRequest),
    Diagnostic(DiagnosticRequest),
    MultipleWrite {
        function: MultipleWriteFunction,
        write: MultipleWrite,
    },
    FileRead(Span),
    FileWrite(Span),
    MaskWrite(MaskWrite),
    ReadWrite(ReadWriteRegisters),
    Fifo(u16),
    Mei(MeiRequest),
    /// A user-defined function code, 65-72 or 100-110 (\[APP\] 5), whose
    /// data is opaque to this codec.
    UserDefined {
        function: u8,
        data: Span,
    },
}

/// Why a request PDU has no reading (\[APP\] 4.1, 5, 6, Annex A).
#[derive(Clone, Copy, Debug)]
pub enum RequestError {
    Empty,
    PduTooLong,
    InvalidFunctionCode(u8),
    UnassignedFunctionCode,
    ReservedFunctionCode,
    LengthMismatch,
    QuantityOutOfRange,
    AddressOutOfRange,
    ByteCountMismatch,
    ByteCountOutOfRange,
    ResponseTooLong,
    IllegalCoilValue,
    ReservedSubfunction,
    IllegalDiagnosticData(DiagnosticSubfunction),
    ReservedMeiType,
    DevIdLengthMismatch,
    IllegalReadDevIdCode,
}

/// Read a whole request PDU. A request function code is 1 to 127 (\[APP\]
/// 4.1); each public code is read by its own reader, a user-defined code
/// keeps its data, and reserved and unassigned codes have no reading.
pub fn read_pdu(pdu: &[u8]) -> Result<Request, RequestError> {
    let function = match byte_at(pdu, 0) {
        Some(function) => function,
        None => return Err(RequestError::Empty),
    };
    if pdu.len() > MAX_PDU {
        return Err(RequestError::PduTooLong);
    }
    if !request_function(function) {
        return Err(RequestError::InvalidFunctionCode(function));
    }
    read_function(function, rest(pdu, 1))
}

/// "Function code "0" is not valid", and 128-255 are "used for exception
/// responses" (\[APP\] 4.1): a request carries 1 to 127.
#[must_use]
pub const fn request_function(function: u8) -> bool {
    (function != 0) & (function < 128)
}

/// The user-defined function codes, 65-72 and 100-110 (\[APP\] 5).
#[must_use]
pub const fn user_defined_function(function: u8) -> bool {
    ((function >= 65) & (function <= 72)) | ((function >= 100) & (function <= 110))
}

/// The function codes reserved for legacy products (\[APP\] Annex A).
const fn reserved_function(function: u8) -> bool {
    (function == 9)
        | (function == 10)
        | (function == 13)
        | (function == 14)
        | (function == 41)
        | (function == 42)
        | (function == 90)
        | (function == 91)
        | (function == 125)
        | (function == 126)
        | (function == 127)
}

/// The data after a request function code, read by that code's reader.
fn read_function(function: u8, data: &[u8]) -> Result<Request, RequestError> {
    match function {
        1 => request_read(ReadFunction::Coils, data),
        2 => request_read(ReadFunction::DiscreteInputs, data),
        3 => request_read(ReadFunction::HoldingRegisters, data),
        4 => request_read(ReadFunction::InputRegisters, data),
        5 => request_single(SingleWriteFunction::Coil, data),
        6 => request_single(SingleWriteFunction::Register, data),
        7 => request_empty(EmptyRequest::ReadExceptionStatus, data),
        8 => request_diagnostic(data),
        11 => request_empty(EmptyRequest::GetCommEventCounter, data),
        12 => request_empty(EmptyRequest::GetCommEventLog, data),
        15 => request_multiple(MultipleWriteFunction::Coils, data),
        16 => request_multiple(MultipleWriteFunction::Registers, data),
        17 => request_empty(EmptyRequest::ReportServerId, data),
        20 => request_file_read(data),
        21 => request_file_write(data),
        22 => request_mask(data),
        23 => request_read_write(data),
        24 => request_fifo(data),
        43 => request_mei(data),
        _ => request_other(function, data),
    }
}

/// A code with no public function: user-defined, reserved, or unassigned
/// (\[APP\] 5, Annex A).
const fn request_other(function: u8, data: &[u8]) -> Result<Request, RequestError> {
    if user_defined_function(function) {
        return Ok(Request::UserDefined {
            function,
            data: Span {
                start: 0,
                end: data.len(),
            },
        });
    }
    if reserved_function(function) {
        return Err(RequestError::ReservedFunctionCode);
    }
    Err(RequestError::UnassignedFunctionCode)
}

fn request_read(function: ReadFunction, data: &[u8]) -> Result<Request, RequestError> {
    match read_request(function, data) {
        Ok(range) => Ok(Request::Read { function, range }),
        Err(error) => Err(read_error(error)),
    }
}

const fn read_error(error: ReadError) -> RequestError {
    match error {
        ReadError::PduTooLong => RequestError::PduTooLong,
        ReadError::LengthMismatch => RequestError::LengthMismatch,
        ReadError::QuantityOutOfRange => RequestError::QuantityOutOfRange,
        ReadError::AddressOutOfRange => RequestError::AddressOutOfRange,
    }
}

fn request_single(function: SingleWriteFunction, data: &[u8]) -> Result<Request, RequestError> {
    match read_single_write(function, data) {
        Ok(write) => Ok(Request::SingleWrite(write)),
        Err(error) => Err(single_error(error)),
    }
}

const fn single_error(error: SingleWriteError) -> RequestError {
    match error {
        SingleWriteError::PduTooLong => RequestError::PduTooLong,
        SingleWriteError::LengthMismatch => RequestError::LengthMismatch,
        SingleWriteError::IllegalCoilValue => RequestError::IllegalCoilValue,
    }
}

fn request_empty(request: EmptyRequest, data: &[u8]) -> Result<Request, RequestError> {
    match read_empty_request(request, data) {
        Ok(request) => Ok(Request::Empty(request)),
        Err(EmptyRequestError::PduTooLong) => Err(RequestError::PduTooLong),
        Err(EmptyRequestError::LengthMismatch) => Err(RequestError::LengthMismatch),
    }
}

fn request_diagnostic(data: &[u8]) -> Result<Request, RequestError> {
    match read_diagnostic_request(data) {
        Ok(request) => Ok(Request::Diagnostic(request)),
        Err(error) => Err(diagnostic_error(error)),
    }
}

const fn diagnostic_error(error: DiagnosticRequestError) -> RequestError {
    match error {
        DiagnosticRequestError::PduTooLong => RequestError::PduTooLong,
        DiagnosticRequestError::LengthMismatch => RequestError::LengthMismatch,
        DiagnosticRequestError::ReservedSubfunction => RequestError::ReservedSubfunction,
        DiagnosticRequestError::IllegalDiagnosticData(sub) => {
            RequestError::IllegalDiagnosticData(sub)
        }
    }
}

fn request_multiple(function: MultipleWriteFunction, data: &[u8]) -> Result<Request, RequestError> {
    match read_multiple_write(function, data) {
        Ok(write) => Ok(Request::MultipleWrite { function, write }),
        Err(error) => Err(multiple_error(error)),
    }
}

const fn multiple_error(error: MultipleWriteError) -> RequestError {
    match error {
        MultipleWriteError::PduTooLong => RequestError::PduTooLong,
        MultipleWriteError::LengthMismatch => RequestError::LengthMismatch,
        MultipleWriteError::QuantityOutOfRange => RequestError::QuantityOutOfRange,
        MultipleWriteError::ByteCountMismatch => RequestError::ByteCountMismatch,
        MultipleWriteError::AddressOutOfRange => RequestError::AddressOutOfRange,
    }
}

fn request_file_read(data: &[u8]) -> Result<Request, RequestError> {
    match read_file_request(data) {
        Ok(span) => Ok(Request::FileRead(span)),
        Err(error) => Err(file_read_error(error)),
    }
}

const fn file_read_error(error: FileReadError) -> RequestError {
    match error {
        FileReadError::PduTooLong => RequestError::PduTooLong,
        FileReadError::LengthMismatch => RequestError::LengthMismatch,
        FileReadError::ByteCountOutOfRange => RequestError::ByteCountOutOfRange,
        FileReadError::ResponseTooLong => RequestError::ResponseTooLong,
        FileReadError::AddressOutOfRange => RequestError::AddressOutOfRange,
    }
}

fn request_file_write(data: &[u8]) -> Result<Request, RequestError> {
    match read_file_write(data) {
        Ok(span) => Ok(Request::FileWrite(span)),
        Err(error) => Err(file_write_error(error)),
    }
}

const fn file_write_error(error: FileWriteError) -> RequestError {
    match error {
        FileWriteError::PduTooLong => RequestError::PduTooLong,
        FileWriteError::LengthMismatch => RequestError::LengthMismatch,
        FileWriteError::ByteCountOutOfRange => RequestError::ByteCountOutOfRange,
        FileWriteError::AddressOutOfRange => RequestError::AddressOutOfRange,
    }
}

fn request_mask(data: &[u8]) -> Result<Request, RequestError> {
    match read_mask_write(data) {
        Ok(write) => Ok(Request::MaskWrite(write)),
        Err(MaskWriteError::PduTooLong) => Err(RequestError::PduTooLong),
        Err(MaskWriteError::LengthMismatch) => Err(RequestError::LengthMismatch),
    }
}

fn request_read_write(data: &[u8]) -> Result<Request, RequestError> {
    match read_read_write(data) {
        Ok(write) => Ok(Request::ReadWrite(write)),
        Err(error) => Err(read_write_error(error)),
    }
}

const fn read_write_error(error: ReadWriteError) -> RequestError {
    match error {
        ReadWriteError::PduTooLong => RequestError::PduTooLong,
        ReadWriteError::LengthMismatch => RequestError::LengthMismatch,
        ReadWriteError::QuantityOutOfRange => RequestError::QuantityOutOfRange,
        ReadWriteError::ByteCountMismatch => RequestError::ByteCountMismatch,
        ReadWriteError::AddressOutOfRange => RequestError::AddressOutOfRange,
    }
}

fn request_fifo(data: &[u8]) -> Result<Request, RequestError> {
    match read_fifo_request(data) {
        Ok(pointer) => Ok(Request::Fifo(pointer)),
        Err(FifoRequestError::PduTooLong) => Err(RequestError::PduTooLong),
        Err(FifoRequestError::LengthMismatch) => Err(RequestError::LengthMismatch),
    }
}

fn request_mei(data: &[u8]) -> Result<Request, RequestError> {
    match read_mei_request(data) {
        Ok(request) => Ok(Request::Mei(request)),
        Err(error) => Err(mei_error(error)),
    }
}

const fn mei_error(error: MeiRequestError) -> RequestError {
    match error {
        MeiRequestError::PduTooLong => RequestError::PduTooLong,
        MeiRequestError::LengthMismatch => RequestError::LengthMismatch,
        MeiRequestError::DevIdLengthMismatch => RequestError::DevIdLengthMismatch,
        MeiRequestError::IllegalReadDevIdCode => RequestError::IllegalReadDevIdCode,
        MeiRequestError::ReservedMeiType => RequestError::ReservedMeiType,
    }
}

/// The function byte, start address, quantity and byte count of a Write
/// Multiple Coils request, then its packed values with the last byte apart.
pub type CoilsEmitter<'a> = Seq<Seq<PutArray<6>, PutBytes<'a>>, PutArray<1>>;

/// Emit a Write Multiple Coils request (15). `packed` holds the coil
/// values, eight to a byte, the lowest coil in the least significant bit
/// (\[APP\] 6.11). The bits past `quantity` in the last byte are written as
/// zero, as "Unused bits in the last data byte should be zero-filled".
/// Quantities outside 1-1968, address spans past 65535 and a `packed` of
/// any length but the quantity's byte count produce no bytes.
pub fn encode_write_coils(start: u16, quantity: u16, packed: &[u8]) -> Option<CoilsEmitter<'_>> {
    if quantity == 0 {
        return None;
    }
    if quantity > 1968 {
        return None;
    }
    if start as u32 + quantity as u32 > 65536 {
        return None;
    }
    let count = (quantity as usize).div_ceil(8);
    if packed.len() != count {
        return None;
    }
    let last = match byte_at(packed, count - 1) {
        Some(last) => last,
        None => return None,
    };
    let full = match packed.get(..count - 1) {
        Some(full) => full,
        None => return None,
    };
    let [s1, s0] = start.to_be_bytes();
    let [q1, q0] = quantity.to_be_bytes();
    let head = [15, s1, s0, q1, q0, count as u8];
    Some(Seq::new(
        Seq::new(PutArray::new(head), PutBytes::new(full)),
        PutArray::new([last & coil_mask(quantity)]),
    ))
}

/// The bits of the last packed byte that hold coils, by the quantity mod 8:
/// all eight, or the low one to seven.
const COIL_MASKS: [u8; 8] = [0xFF, 0x01, 0x03, 0x07, 0x0F, 0x1F, 0x3F, 0x7F];

/// The bits of the last packed byte that hold coils.
const fn coil_mask(quantity: u16) -> u8 {
    COIL_MASKS[(quantity % 8) as usize]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::emit_in;

    #[test]
    fn file_reads_check_the_complete_response_before_addresses() {
        for quantity in 0_u16..=u16::MAX {
            let [q1, q0] = quantity.to_be_bytes();
            let data = [7, 6, 0, 1, 0, 0, q1, q0];
            let result = read_file_request(&data);
            if quantity <= 121 {
                assert_eq!(result.unwrap(), Span { start: 1, end: 8 });
            } else {
                assert!(matches!(result, Err(FileReadError::ResponseTooLong)));
            }
        }
        for (reference, file, record, quantity, valid) in [
            (6, 1_u16, 9999_u16, 1_u16, true),
            (6, u16::MAX, 9999, 0, true),
            (6, 1, 10000, 0, false),
            (6, 1, 9999, 2, false),
            (6, 0, 0, 1, false),
            (5, 1, 0, 1, false),
        ] {
            let sub = FileReadSub {
                reference,
                file: U16::new(file),
                record: U16::new(record),
                quantity: U16::new(quantity),
            };
            let wire = sub.as_bytes();
            let [f1, f0] = file.to_be_bytes();
            let [r1, r0] = record.to_be_bytes();
            let [q1, q0] = quantity.to_be_bytes();
            assert_eq!(wire, [reference, f1, f0, r1, r0, q1, q0]);
            assert_eq!(FileReadSub::read_from_prefix(&wire), Ok((sub, &[][..])));
            let mut data = vec![7];
            data.extend_from_slice(&wire);
            if valid {
                assert_eq!(read_file_request(&data).unwrap(), Span { start: 1, end: 8 });
            } else {
                assert!(matches!(
                    read_file_request(&data),
                    Err(FileReadError::AddressOutOfRange)
                ));
            }
        }
        let full = [14, 6, 0, 1, 0, 0, 0, 60, 6, 0, 2, 0, 0, 0, 60];
        assert_eq!(
            read_file_request(&full).unwrap(),
            Span { start: 1, end: 15 }
        );
        let mut too_long = full;
        too_long[1] = 5;
        too_long[14] = 61;
        assert!(matches!(
            read_file_request(&too_long),
            Err(FileReadError::ResponseTooLong)
        ));
        let mut invalid_second = full;
        invalid_second[8] = 5;
        assert!(matches!(
            read_file_request(&invalid_second),
            Err(FileReadError::AddressOutOfRange)
        ));
        let mut maximum = vec![245];
        for _ in 0..35 {
            maximum.extend_from_slice(&[6, 0, 1, 0, 0, 0, 2]);
        }
        assert_eq!(
            read_file_request(&maximum).unwrap(),
            Span { start: 1, end: 246 }
        );
    }

    #[test]
    fn file_read_lengths_and_counts_have_the_specified_error_order() {
        assert!(matches!(
            read_file_request(&[]),
            Err(FileReadError::LengthMismatch)
        ));
        for count in 0_u8..=u8::MAX {
            let data = vec![count];
            if (7..=245).contains(&count) {
                assert!(matches!(
                    read_file_request(&data),
                    Err(FileReadError::LengthMismatch)
                ));
            } else {
                assert!(matches!(
                    read_file_request(&data),
                    Err(FileReadError::ByteCountOutOfRange)
                ));
            }
        }
        for count in 7_u8..=245 {
            let mut data = vec![0; 1 + count as usize];
            data[0] = count;
            if count % 7 == 0 {
                assert!(matches!(
                    read_file_request(&data),
                    Err(FileReadError::AddressOutOfRange)
                ));
            } else {
                assert!(matches!(
                    read_file_request(&data),
                    Err(FileReadError::ByteCountOutOfRange)
                ));
            }
        }
        for length in [253, 65536] {
            let mut data = vec![0; length];
            data[0] = 1;
            assert!(matches!(
                read_file_request(&data),
                Err(FileReadError::PduTooLong)
            ));
        }
    }

    #[test]
    fn mask_writes_preserve_all_words_and_refuse_inexact_lengths() {
        for address in [0_u16, 1, 0x1234, u16::MAX] {
            for and_mask in [0_u16, 0x00F2, u16::MAX] {
                for or_mask in [0_u16, 0x0025, u16::MAX] {
                    let [a1, a0] = address.to_be_bytes();
                    let [n1, n0] = and_mask.to_be_bytes();
                    let [o1, o0] = or_mask.to_be_bytes();
                    let bytes = [a1, a0, n1, n0, o1, o0];
                    let parsed = read_mask_write(&bytes).unwrap();
                    assert_eq!(parsed, MaskWrite::new(address, and_mask, or_mask));
                    assert_eq!(parsed.as_bytes(), bytes);
                    for room in 1..=7 {
                        let mut expected = vec![22];
                        expected.extend_from_slice(&bytes);
                        assert_eq!(emit_in(encode_mask_write(parsed).unwrap(), room), expected);
                    }
                }
            }
        }
        for length in [0, 1, 2, 3, 4, 5, 7, 252] {
            assert!(matches!(
                read_mask_write(&vec![0; length]),
                Err(MaskWriteError::LengthMismatch)
            ));
        }
        for length in [253, 65536] {
            assert!(matches!(
                read_mask_write(&vec![0; length]),
                Err(MaskWriteError::PduTooLong)
            ));
        }
    }

    #[test]
    fn diagnostic_requests_check_subfunctions_and_data() {
        for (code, data) in [
            (0_u16, &[][..]),
            (0, &[0xAB, 0xCD][..]),
            (1, &[0, 0][..]),
            (1, &[0xFF, 0][..]),
            (2, &[0, 0][..]),
            (3, &[0x2C, 0][..]),
            (4, &[0, 0][..]),
            (10, &[0, 0][..]),
            (11, &[0, 0][..]),
            (12, &[0, 0][..]),
            (13, &[0, 0][..]),
            (14, &[0, 0][..]),
            (15, &[0, 0][..]),
            (16, &[0, 0][..]),
            (17, &[0, 0][..]),
            (18, &[0, 0][..]),
            (20, &[0, 0][..]),
        ] {
            let mut body = code.to_be_bytes().to_vec();
            body.extend_from_slice(data);
            assert!(read_diagnostic_request(&body).is_ok());
        }
        for code in [5_u16, 9, 19, 21, u16::MAX] {
            let body = code.to_be_bytes();
            assert!(matches!(
                read_diagnostic_request(&body),
                Err(DiagnosticRequestError::ReservedSubfunction)
            ));
        }
        for body in [
            &[0, 0, 0xAB][..],
            &[0, 1, 0, 1][..],
            &[0, 2, 1, 0][..],
            &[0, 3, 1, 1][..],
        ] {
            assert!(matches!(
                read_diagnostic_request(body),
                Err(DiagnosticRequestError::IllegalDiagnosticData(_))
            ));
        }
        assert!(matches!(
            read_diagnostic_request(&[0]),
            Err(DiagnosticRequestError::LengthMismatch)
        ));
        assert!(matches!(
            read_diagnostic_request(&[0; 253]),
            Err(DiagnosticRequestError::PduTooLong)
        ));
    }

    #[test]
    fn mei_requests_keep_canopen_data_and_check_device_id_codes() {
        for payload in [&[][..], &[0x12][..], &[0x12, 0x34][..]] {
            let mut body = vec![0x0D];
            body.extend_from_slice(payload);
            assert!(matches!(
                read_mei_request(&body),
                Ok(MeiRequest::Canopen { payload: span })
                    if span.of(&body) == Some(payload)
            ));
        }
        for (code, decoded) in [
            (1, DeviceIdCode::Basic),
            (2, DeviceIdCode::Regular),
            (3, DeviceIdCode::Extended),
            (4, DeviceIdCode::Specific),
        ] {
            assert!(matches!(
                read_mei_request(&[0x0E, code, 0xFF]),
                Ok(MeiRequest::DeviceId { code: found, object_id: 0xFF }) if found == decoded
            ));
        }
        for code in [0, 5, 255] {
            assert!(matches!(
                read_mei_request(&[0x0E, code, 0]),
                Err(MeiRequestError::IllegalReadDevIdCode)
            ));
        }
        for body in [&[0x0E][..], &[0x0E, 1][..], &[0x0E, 1, 0, 0][..]] {
            assert!(matches!(
                read_mei_request(body),
                Err(MeiRequestError::DevIdLengthMismatch)
            ));
        }
        assert!(matches!(
            read_mei_request(&[]),
            Err(MeiRequestError::LengthMismatch)
        ));
        assert!(matches!(
            read_mei_request(&[0]),
            Err(MeiRequestError::ReservedMeiType)
        ));
        assert!(matches!(
            read_mei_request(&[0; 253]),
            Err(MeiRequestError::PduTooLong)
        ));
    }

    #[test]
    fn fifo_pointer_reads_two_big_endian_bytes() {
        for pointer in [0, 1, 0x04DE, u16::MAX] {
            let body = pointer.to_be_bytes();
            assert!(matches!(read_fifo_request(&body), Ok(found) if found == pointer));
        }
        for length in [0, 1, 3, 252] {
            assert!(matches!(
                read_fifo_request(&vec![0; length]),
                Err(FifoRequestError::LengthMismatch)
            ));
        }
        assert!(matches!(
            read_fifo_request(&[0; 253]),
            Err(FifoRequestError::PduTooLong)
        ));
    }

    #[test]
    fn empty_requests_accept_only_an_empty_body() {
        for request in [
            EmptyRequest::ReadExceptionStatus,
            EmptyRequest::GetCommEventCounter,
            EmptyRequest::GetCommEventLog,
            EmptyRequest::ReportServerId,
        ] {
            assert!(read_empty_request(request, &[]).is_ok());
            for length in [1, 2, 4, 252] {
                assert!(matches!(
                    read_empty_request(request, &vec![0; length]),
                    Err(EmptyRequestError::LengthMismatch)
                ));
            }
            assert!(matches!(
                read_empty_request(request, &[0; 253]),
                Err(EmptyRequestError::PduTooLong)
            ));
        }
    }

    #[test]
    fn multiple_writes_check_quantity_count_length_and_span() {
        fn body(start: u16, quantity: u16, count: u8, values: usize) -> std::vec::Vec<u8> {
            let mut bytes = start.to_be_bytes().to_vec();
            bytes.extend_from_slice(&quantity.to_be_bytes());
            bytes.push(count);
            bytes.resize(5 + values, 0xA5);
            bytes
        }
        let cases = [
            (MultipleWriteFunction::Coils, 1968_u16, 246_usize),
            (MultipleWriteFunction::Registers, 123, 246),
        ];
        for (function, max, max_bytes) in cases {
            let bytes_for = |q: u16| match function {
                MultipleWriteFunction::Coils => (q as usize).div_ceil(8),
                MultipleWriteFunction::Registers => 2 * q as usize,
            };
            assert_eq!(bytes_for(max), max_bytes);
            for quantity in [1_u16, 2, 7, 8, 9, max - 1, max] {
                let n = bytes_for(quantity);
                let start = 65536 - quantity as u32;
                for start in [0_u16, 0x1234, start as u16] {
                    let data = body(start, quantity, n as u8, n);
                    let write = read_multiple_write(function, &data).unwrap();
                    assert_eq!(write.start, start);
                    assert_eq!(write.quantity, quantity);
                    assert_eq!((write.values.start, write.values.end), (5, 5 + n));
                }
                let over = 65536 - quantity as u32 + 1;
                if over <= u16::MAX as u32 {
                    assert!(matches!(
                        read_multiple_write(function, &body(over as u16, quantity, n as u8, n)),
                        Err(MultipleWriteError::AddressOutOfRange)
                    ));
                }
                assert!(matches!(
                    read_multiple_write(function, &body(0, quantity, n as u8 + 1, n + 1)),
                    Err(MultipleWriteError::ByteCountMismatch)
                ));
                for values in [n - 1, n + 1] {
                    assert!(matches!(
                        read_multiple_write(function, &body(0, quantity, n as u8, values)),
                        Err(MultipleWriteError::LengthMismatch)
                    ));
                }
            }
            for quantity in [0_u16, max + 1, u16::MAX] {
                assert!(matches!(
                    read_multiple_write(function, &body(0xFFFF, quantity, 0, 0)),
                    Err(MultipleWriteError::QuantityOutOfRange)
                ));
            }
            for length in [0, 1, 4] {
                assert!(matches!(
                    read_multiple_write(function, &vec![0; length]),
                    Err(MultipleWriteError::LengthMismatch)
                ));
            }
            assert!(matches!(
                read_multiple_write(function, &vec![0; 253]),
                Err(MultipleWriteError::PduTooLong)
            ));
        }
    }

    #[test]
    fn read_write_requests_check_both_ranges_count_and_length() {
        fn body(read: (u16, u16), write: (u16, u16), count: u8, words: usize) -> std::vec::Vec<u8> {
            let mut bytes = read.0.to_be_bytes().to_vec();
            bytes.extend_from_slice(&read.1.to_be_bytes());
            bytes.extend_from_slice(&write.0.to_be_bytes());
            bytes.extend_from_slice(&write.1.to_be_bytes());
            bytes.push(count);
            bytes.resize(9 + words, 0x5A);
            bytes
        }
        assert!(read_read_write(&body((0, 1), (0, 1), 2, 2)).is_ok());
        for (rq, wq) in [(2_u16, 2_u16), (125, 121), (3, 7)] {
            let n = 2 * wq as usize;
            let data = body((0x0003, rq), (0x000E, wq), n as u8, n);
            let parsed = read_read_write(&data).unwrap();
            assert_eq!(
                (parsed.read.start.get(), parsed.read.quantity.get()),
                (0x0003, rq)
            );
            assert_eq!(
                (parsed.write.start.get(), parsed.write.quantity.get()),
                (0x000E, wq)
            );
            assert_eq!((parsed.values.start, parsed.values.end), (9, 9 + n));
            let read_edge = (65536 - rq as u32) as u16;
            let write_edge = (65536 - wq as u32) as u16;
            let edge = body((read_edge, rq), (write_edge, wq), n as u8, n);
            assert!(read_read_write(&edge).is_ok());
            for bad in [
                body(((65536 - rq as u32 + 1) as u16, rq), (0, wq), n as u8, n),
                body((0, rq), ((65536 - wq as u32 + 1) as u16, wq), n as u8, n),
            ] {
                assert!(matches!(
                    read_read_write(&bad),
                    Err(ReadWriteError::AddressOutOfRange)
                ));
            }
            assert!(matches!(
                read_read_write(&body((0, rq), (0, wq), n as u8 + 2, n)),
                Err(ReadWriteError::ByteCountMismatch)
            ));
            for words in [n - 1, n + 1] {
                assert!(matches!(
                    read_read_write(&body((0, rq), (0, wq), n as u8, words)),
                    Err(ReadWriteError::LengthMismatch)
                ));
            }
        }
        for (rq, wq) in [
            (0_u16, 1_u16),
            (126, 1),
            (1, 0),
            (1, 122),
            (u16::MAX, u16::MAX),
        ] {
            assert!(matches!(
                read_read_write(&body((0xFFFF, rq), (0xFFFF, wq), 2, 2)),
                Err(ReadWriteError::QuantityOutOfRange)
            ));
        }
        for length in [0, 4, 8] {
            assert!(matches!(
                read_read_write(&vec![0; length]),
                Err(ReadWriteError::LengthMismatch)
            ));
        }
        assert!(matches!(
            read_read_write(&vec![0; 253]),
            Err(ReadWriteError::PduTooLong)
        ));
    }

    #[test]
    fn single_writes_preserve_words_and_enforce_coil_values() {
        for address in [0, 1, 0x1234, u16::MAX] {
            for value in [0, 1, 0xFF00, u16::MAX] {
                let [a1, a0] = address.to_be_bytes();
                let [v1, v0] = value.to_be_bytes();
                let data = [a1, a0, v1, v0];
                assert!(matches!(
                    read_single_write(SingleWriteFunction::Register, &data),
                    Ok(SingleWriteRequest::Register { address: a, value: v })
                        if a == address && v == value
                ));
                match value {
                    0 | 0xFF00 => assert!(matches!(
                        read_single_write(SingleWriteFunction::Coil, &data),
                        Ok(SingleWriteRequest::Coil { address: a, on })
                            if a == address && on == (value == 0xFF00)
                    )),
                    _ => assert!(matches!(
                        read_single_write(SingleWriteFunction::Coil, &data),
                        Err(SingleWriteError::IllegalCoilValue)
                    )),
                }
            }
        }
        for length in [0, 1, 3, 5, 252] {
            assert!(matches!(
                read_single_write(SingleWriteFunction::Coil, &vec![255; length]),
                Err(SingleWriteError::LengthMismatch)
            ));
        }
        assert!(matches!(
            read_single_write(SingleWriteFunction::Coil, &[255; 253]),
            Err(SingleWriteError::PduTooLong)
        ));
    }

    #[test]
    fn read_replies_match_the_request_and_reject_malformed_pdus() {
        for (function, code, max) in [
            (ReadFunction::Coils, 1, 2000),
            (ReadFunction::DiscreteInputs, 2, 2000),
            (ReadFunction::HoldingRegisters, 3, 125),
            (ReadFunction::InputRegisters, 4, 125),
        ] {
            for quantity in 1..=max {
                let request = ReadRange::new(0, quantity);
                let count = read_bytes(function, quantity);
                let mut pdu = vec![0; count + 2];
                pdu[0] = code;
                pdu[1] = count as u8;
                let Ok(ReadResponse::Normal(span)) = read_response(function, request, &pdu) else {
                    panic!("a complete zero-valued read reply");
                };
                assert_eq!((span.start, span.end), (2, pdu.len()));
                assert!(matches!(
                    read_response(function, request, &pdu[..pdu.len() - 1]),
                    Err(ResponseError::LengthMismatch)
                ));
                pdu.push(0);
                assert!(matches!(
                    read_response(function, request, &pdu),
                    Err(ResponseError::LengthMismatch)
                ));
                pdu.pop();
                pdu[1] = count as u8 ^ 1;
                assert!(matches!(
                    read_response(function, request, &pdu),
                    Err(ResponseError::ByteCountMismatch)
                ));
                pdu[1] = count as u8;
                for last in 0..=255u8 {
                    let end = pdu.len() - 1;
                    pdu[end] = last;
                    let padding_ok = match function {
                        ReadFunction::Coils | ReadFunction::DiscreteInputs => {
                            quantity % 8 == 0 || u16::from(last) < 1 << (quantity % 8)
                        }
                        _ => true,
                    };
                    assert_eq!(read_response(function, request, &pdu).is_ok(), padding_ok);
                }
            }
            let request = ReadRange::new(0, 1);
            // [APP] 4.1, 7: the codes a server may give a read are 01 to 04,
            // busy and the gateway codes. Any other is an incorrect format.
            for exception in 0..=255 {
                let result = read_response(function, request, &[code + 128, exception]);
                if matches!(exception, 1..=4 | 6 | 10 | 11) {
                    let Ok(ReadResponse::Exception {
                        function: f,
                        code: c,
                    }) = result
                    else {
                        panic!("an exception is distinct from a normal reply");
                    };
                    assert_eq!((f, c), (code + 128, exception));
                } else {
                    assert!(matches!(result, Err(ResponseError::BadExceptionCode)));
                }
            }
            assert!(matches!(
                read_response(function, request, &[]),
                Err(ResponseError::LengthMismatch)
            ));
            assert!(matches!(
                read_response(function, request, &[code]),
                Err(ResponseError::LengthMismatch)
            ));
            assert!(matches!(
                read_response(function, request, &[127]),
                Err(ResponseError::UnexpectedFunctionCode)
            ));
            assert!(matches!(
                read_response(function, request, &vec![code; 254]),
                Err(ResponseError::PduTooLong)
            ));
            assert!(matches!(
                read_response(function, request, &[code + 128, 1, 0]),
                Err(ResponseError::LengthMismatch)
            ));
            let invalid = ReadRange::new(65535, 2);
            assert!(matches!(
                read_response(function, invalid, &[]),
                Err(ResponseError::InvalidRequest)
            ));
        }
    }

    #[test]
    fn read_emission_obeys_each_function_range_and_output_cut() {
        for (function, code, max) in [
            (ReadFunction::Coils, 1, 2000u16),
            (ReadFunction::DiscreteInputs, 2, 2000),
            (ReadFunction::HoldingRegisters, 3, 125),
            (ReadFunction::InputRegisters, 4, 125),
        ] {
            for quantity in [1, max] {
                for start in [0, (65536u32 - u32::from(quantity)) as u16] {
                    let [a1, a0] = start.to_be_bytes();
                    let [q1, q0] = quantity.to_be_bytes();
                    for room in 1..=5 {
                        let emitter =
                            encode_read(function, ReadRange::new(start, quantity)).unwrap();
                        assert_eq!(emit_in(emitter, room), [code, a1, a0, q1, q0]);
                    }
                }
            }
            for range in [
                ReadRange::new(0, 0),
                ReadRange::new(0, max + 1),
                ReadRange::new(u16::MAX, 2),
            ] {
                assert!(encode_read(function, range).is_none());
            }
        }
    }

    #[test]
    fn reads_check_lengths_quantities_and_the_last_address() {
        for (function, max) in [
            (ReadFunction::Coils, 2000u16),
            (ReadFunction::DiscreteInputs, 2000),
            (ReadFunction::HoldingRegisters, 125),
            (ReadFunction::InputRegisters, 125),
        ] {
            for quantity in 0..=u16::MAX {
                let [hi, lo] = quantity.to_be_bytes();
                let result = read_request(function, &[0, 0, hi, lo]);
                if quantity == 0 || quantity > max {
                    assert!(matches!(result, Err(ReadError::QuantityOutOfRange)));
                } else {
                    let range = result.unwrap();
                    assert_eq!(range.start.get(), 0);
                    assert_eq!(range.quantity.get(), quantity);
                    let start = (65536u32 - u32::from(quantity)) as u16;
                    let [s1, s0] = start.to_be_bytes();
                    assert!(read_request(function, &[s1, s0, hi, lo]).is_ok());
                    if quantity > 1 {
                        let [s1, s0] = (start + 1).to_be_bytes();
                        assert!(matches!(
                            read_request(function, &[s1, s0, hi, lo]),
                            Err(ReadError::AddressOutOfRange)
                        ));
                    }
                }
            }
            for length in [0, 1, 2, 3, 5, 252] {
                assert!(matches!(
                    read_request(function, &vec![255; length]),
                    Err(ReadError::LengthMismatch)
                ));
            }
            for length in [253, 65536] {
                assert!(matches!(
                    read_request(function, &vec![255; length]),
                    Err(ReadError::PduTooLong)
                ));
            }
            assert!(matches!(
                read_request(function, &[255, 255, 0, 0]),
                Err(ReadError::QuantityOutOfRange)
            ));
        }
    }

    #[test]
    fn exceptions_preserve_every_response_byte_and_code() {
        for function in 0..=u8::MAX {
            for code in 0..=u8::MAX {
                let result = encode_exception(function, code);
                if function < 128 {
                    assert!(result.is_none());
                } else {
                    assert_eq!(emit_in(result.unwrap(), 1), [function, code]);
                }
            }
        }
    }

    #[test]
    fn adu_emission_uses_the_derived_length_and_borrows_the_pdu() {
        for length in [1, 2, 5, 252, 253] {
            let pdu = vec![42; length];
            for room in [1, 2, 7, 260] {
                let emitter = encode_adu(0x1501, 0x1234, 255, &pdu).unwrap();
                let wire = emit_in(emitter, room);
                assert_eq!(&wire[..4], &[0x15, 1, 0x12, 0x34]);
                assert_eq!(&wire[4..6], &((length + 1) as u16).to_be_bytes());
                assert_eq!(wire[6], 255);
                assert_eq!(&wire[7..], pdu.as_slice());
                assert!(matches!(frame(&wire), Frame::Adu { end, .. } if end == wire.len()));
            }
        }
        assert!(encode_adu(0, 0, 0, &[]).is_none());
        assert!(encode_adu(0, 0, 0, &[0; 254]).is_none());
    }

    #[test]
    fn mbap_fields_round_trip_at_every_cut() {
        for transaction in [0, 0x1501, u16::MAX] {
            for protocol in [0, 1, u16::MAX] {
                for length in [0, 1, 2, 254, 255, u16::MAX] {
                    let header = Header::new(transaction, protocol, length, 255);
                    let bytes = header.as_bytes();
                    let [t1, t0] = transaction.to_be_bytes();
                    let [p1, p0] = protocol.to_be_bytes();
                    let [l1, l0] = length.to_be_bytes();
                    assert_eq!(bytes, [t1, t0, p1, p0, l1, l0, 255]);
                    assert_eq!(Header::read_from_prefix(&bytes), Ok((header, &[][..])));
                    for cut in 0..HEADER_LEN {
                        assert!(Header::read_from_prefix(&bytes[..cut]).is_err());
                    }
                }
            }
        }
    }

    #[test]
    fn framing_preserves_protocol_and_leaves_following_bytes() {
        let bytes = [0x15, 1, 0x12, 0x34, 0, 6, 255, 3, 0, 4, 0, 1, 42, 43];
        for cut in 0..12 {
            assert!(matches!(frame(&bytes[..cut]), Frame::NeedMore));
        }
        let Frame::Adu { header, pdu, end } = frame(&bytes) else {
            panic!("a complete ADU must be framed");
        };
        assert_eq!(header.transaction.get(), 0x1501);
        assert_eq!(header.protocol.get(), 0x1234);
        assert_eq!(header.unit, 255);
        assert_eq!(pdu.of(&bytes), Some(&bytes[7..12]));
        assert_eq!(&bytes[end..], &[42, 43]);
    }

    #[test]
    fn every_length_obeys_the_wire_boundary() {
        for length in 0..=u16::MAX {
            let [hi, lo] = length.to_be_bytes();
            let mut bytes = [0; 261];
            bytes[4] = hi;
            bytes[5] = lo;
            for cut in 0..7 {
                assert!(matches!(frame(&bytes[..cut]), Frame::NeedMore));
            }
            match length {
                0..=1 => assert!(matches!(frame(&bytes), Frame::LengthTooSmall(n) if n == length)),
                2..=254 => {
                    let end = 6 + usize::from(length);
                    assert!(matches!(frame(&bytes[..end - 1]), Frame::NeedMore));
                    assert!(matches!(frame(&bytes[..end]), Frame::Adu { end: n, .. } if n == end));
                }
                _ => assert!(matches!(frame(&bytes), Frame::LengthTooLarge(n) if n == length)),
            }
        }
    }

    #[test]
    fn every_function_code_reads_as_the_application_protocol_classes_it() {
        for function in 0_u8..=255 {
            let result = read_pdu(&[function]);
            match function {
                0 | 128..=255 => {
                    assert!(
                        matches!(result, Err(RequestError::InvalidFunctionCode(f)) if f == function)
                    );
                }
                65..=72 | 100..=110 => assert!(matches!(
                    result,
                    Ok(Request::UserDefined { function: f, data: Span { start: 0, end: 0 } })
                        if f == function
                )),
                9 | 10 | 13 | 14 | 41 | 42 | 90 | 91 | 125..=127 => {
                    assert!(matches!(result, Err(RequestError::ReservedFunctionCode)));
                }
                1..=8 | 11 | 12 | 15..=17 | 20..=24 | 43 => {
                    assert!(!matches!(
                        result,
                        Err(RequestError::InvalidFunctionCode(_)
                            | RequestError::ReservedFunctionCode
                            | RequestError::UnassignedFunctionCode)
                    ));
                }
                _ => assert!(matches!(result, Err(RequestError::UnassignedFunctionCode))),
            }
        }
        assert!(matches!(read_pdu(&[]), Err(RequestError::Empty)));
        assert!(matches!(read_pdu(&[0; 254]), Err(RequestError::PduTooLong)));
        assert!(matches!(
            read_pdu(&[100, 1, 2, 3]),
            Ok(Request::UserDefined {
                function: 100,
                data: Span { start: 0, end: 3 }
            })
        ));
    }

    #[test]
    fn whole_requests_read_as_their_function_readers_read_them() {
        // [APP] 6.1, 6.5, 6.16 and 6.18 examples.
        assert!(matches!(
            read_pdu(&[1, 0, 0x13, 0, 0x13]),
            Ok(Request::Read { function: ReadFunction::Coils, range })
                if range == ReadRange::new(0x13, 0x13)
        ));
        assert!(matches!(
            read_pdu(&[5, 0, 0xAC, 0xFF, 0]),
            Ok(Request::SingleWrite(SingleWriteRequest::Coil {
                address: 0xAC,
                on: true
            }))
        ));
        assert!(matches!(
            read_pdu(&[5, 0, 0xAC, 0x12, 0]),
            Err(RequestError::IllegalCoilValue)
        ));
        assert!(matches!(
            read_pdu(&[22, 0, 4, 0, 0xF2, 0, 0x25]),
            Ok(Request::MaskWrite(write)) if write == MaskWrite::new(4, 0xF2, 0x25)
        ));
        assert!(matches!(
            read_pdu(&[24, 4, 0xDE]),
            Ok(Request::Fifo(0x04DE))
        ));
        assert!(matches!(
            read_pdu(&[7]),
            Ok(Request::Empty(EmptyRequest::ReadExceptionStatus))
        ));
        assert!(matches!(
            read_pdu(&[7, 0]),
            Err(RequestError::LengthMismatch)
        ));
    }

    #[test]
    fn file_writes_read_whole_sub_requests_and_check_their_addresses() {
        // [APP] 6.15 example: file 4, record 7, three registers.
        let data = [
            0x0D, 6, 0, 4, 0, 7, 0, 3, 0x06, 0xAF, 0x04, 0xBE, 0x10, 0x0D,
        ];
        assert_eq!(read_file_write(&data).unwrap(), Span { start: 1, end: 14 });
        let mut pdu = [0; 15];
        pdu[0] = 21;
        pdu[1..].copy_from_slice(&data);
        assert!(matches!(
            read_pdu(&pdu),
            Ok(Request::FileWrite(Span { start: 1, end: 14 }))
        ));
        // The record length claims four registers: the sub-request runs past the data.
        let short = [
            0x0D, 6, 0, 4, 0, 7, 0, 4, 0x06, 0xAF, 0x04, 0xBE, 0x10, 0x0D,
        ];
        assert!(matches!(
            read_file_write(&short),
            Err(FileWriteError::LengthMismatch)
        ));
        // Reference type 5 and file 0 are refused as addresses.
        let mut bad = data;
        bad[1] = 5;
        assert!(matches!(
            read_file_write(&bad),
            Err(FileWriteError::AddressOutOfRange)
        ));
        let mut zero = data;
        zero[3] = 0;
        assert!(matches!(
            read_file_write(&zero),
            Err(FileWriteError::AddressOutOfRange)
        ));
        // Record 9998 with three registers passes the last record.
        let mut late = data;
        late[4] = 0x27;
        late[5] = 0x0E;
        assert!(matches!(
            read_file_write(&late),
            Err(FileWriteError::AddressOutOfRange)
        ));
        assert!(matches!(
            read_file_write(&[8]),
            Err(FileWriteError::ByteCountOutOfRange)
        ));
        assert!(matches!(
            read_file_write(&[252]),
            Err(FileWriteError::ByteCountOutOfRange)
        ));
        assert!(matches!(
            read_file_write(&[]),
            Err(FileWriteError::LengthMismatch)
        ));
        // Two sub-requests, then a trailing head too short to be one.
        let two = [
            0x14, 6, 0, 1, 0, 0, 0, 1, 0, 1, 6, 0, 2, 0, 0, 0, 1, 0, 2, 9, 9,
        ];
        assert!(matches!(
            read_file_write(&two),
            Err(FileWriteError::LengthMismatch)
        ));
        let mut whole = [0; 19];
        whole.copy_from_slice(&two[..19]);
        whole[0] = 18;
        assert_eq!(read_file_write(&whole).unwrap(), Span { start: 1, end: 19 });
    }

    #[test]
    fn coil_writes_zero_the_unused_bits_of_their_last_byte() {
        // [APP] 6.11 example: ten coils from coil 20, CD 01.
        let emitter = encode_write_coils(19, 10, &[0xCD, 0x01]).unwrap();
        assert_eq!(emit_in(emitter, 64), [15, 0, 0x13, 0, 0x0A, 2, 0xCD, 0x01]);
        let emitter = encode_write_coils(19, 10, &[0xCD, 0xFF]).unwrap();
        assert_eq!(emit_in(emitter, 64), [15, 0, 0x13, 0, 0x0A, 2, 0xCD, 0x03]);
        for room in 1..9 {
            let emitter = encode_write_coils(19, 10, &[0xCD, 0xFF]).unwrap();
            assert_eq!(
                emit_in(emitter, room),
                [15, 0, 0x13, 0, 0x0A, 2, 0xCD, 0x03]
            );
        }
        let emitter = encode_write_coils(0, 16, &[0xFF, 0xFF]).unwrap();
        assert_eq!(emit_in(emitter, 64), [15, 0, 0, 0, 16, 2, 0xFF, 0xFF]);
        assert!(encode_write_coils(0, 0, &[]).is_none());
        assert!(encode_write_coils(0, 1969, &[0; 247]).is_none());
        assert!(encode_write_coils(65535, 2, &[0]).is_none());
        assert!(encode_write_coils(0, 9, &[0]).is_none());
        for quantity in 1_u16..=1968 {
            let count = usize::from(quantity).div_ceil(8);
            let packed = [0xFF; 246];
            let wire = emit_in(
                encode_write_coils(7, quantity, &packed[..count]).unwrap(),
                300,
            );
            assert_eq!(wire.len(), 6 + count);
            let read = read_pdu(&wire);
            assert!(matches!(
                read,
                Ok(Request::MultipleWrite {
                    function: MultipleWriteFunction::Coils,
                    write: MultipleWrite { start: 7, quantity: q, .. },
                }) if q == quantity
            ));
            let used = quantity % 8;
            if used != 0 {
                assert_eq!(wire[wire.len() - 1], (1_u8 << used) - 1);
            }
        }
    }
}
