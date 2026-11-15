//! Modbus/TCP: frames, requests and responses, with no I/O.
//!
//! Messages, after the Modbus Application Protocol Specification V1.1b3
//! and the Modbus Messaging on TCP/IP Implementation Guide V1.0b:
//!
//! - [`Frame`]: the MBAP header and the PDU it carries.
//! - [`Request`], the PDU a client sends: read coils (1), read discrete
//!   inputs (2), read holding registers (3), read input registers (4),
//!   write single coil (5), write single register (6), write multiple
//!   coils (15), write multiple registers (16), the encapsulated interface
//!   (43) with read device identification (MEI type 14), and any other
//!   function with its data unread.
//! - [`Response`], the PDU a server answers with: the same functions, an
//!   exception (the function code with its top bit set, then the
//!   exception code), and any other function with its data unread.
//!
//! Modbus is how most industrial equipment is read and controlled: a PLC
//! holds coils (single bits it can switch) and registers (16-bit values),
//! and a client reads and writes them by address. Modbus/TCP carries each
//! message over a TCP connection, usually on port 502, behind a 7-byte
//! header.
//!
//! Every message is a layout. A frame is read from the connection's bytes,
//! cut anywhere. Its PDU is then read as a [`Request`] or a [`Response`]:
//! feed the parser the PDU's bytes and tell it the input is over, since a
//! PDU of a function this module does not read runs to the end of its
//! frame. Bytes the parser leaves unused are a PDU too long for its
//! function, which a server answers as a bad value.
//!
//! Every rule the specification puts on a value is checked as the value
//! arrives, because the agent can send any bytes it likes. A request that
//! breaks one gives an [`Error`] that names the [`Exception`] a server
//! answers it with. An emitter refuses a value its parser would refuse.
//!
//! ```
//! use fictionet_codec::layout::Layout;
//! use fictionet_codec::{Emit, Fed, Parse};
//! use fictionet_protocols::modbus::{Error, Exception, Frame, ReadRegisters, Request};
//!
//! // Read 1 holding register at address 2, transaction 7, unit 1.
//! let bytes = [0, 7, 0, 0, 0, 6, 1, 3, 0, 2, 0, 1];
//! let Ok((12, Fed::Last(frame))) = Frame::parser().feed(&bytes) else {
//!     panic!("a whole frame");
//! };
//! assert_eq!((frame.transaction, frame.unit), (7, 1));
//! let pdu = frame.pdu.of(&bytes).ok_or(Error::Length)?;
//! let (used, request) = Request::parser().feed(pdu)?;
//! assert_eq!(used, pdu.len());
//! let read = ReadRegisters { address: 2, quantity: 1 };
//! assert_eq!(request, Fed::Last(Request::ReadHoldingRegisters(read)));
//!
//! // A quantity of 0 is refused where it ends, and the error says what a
//! // server answers.
//! let refused = Request::parser().feed(&[3, 0, 2, 0, 0]);
//! assert_eq!(refused, Err(Error::Quantity));
//! assert_eq!(Error::Quantity.exception(), Some(Exception::IllegalDataValue));
//!
//! // The reply: an exception PDU, then the frame around it.
//! let reply = [3 | 0x80, Exception::IllegalDataValue.code()];
//! let mut frame = frame;
//! frame.pdu = fictionet_codec::parse::Span { start: 0, end: 2 };
//! let mut out = [0; 16];
//! let (written, done) = Frame::emitter(&frame, &reply)?.emit(&mut out);
//! assert!(done);
//! assert_eq!(&out[..written], &[0, 7, 0, 0, 0, 3, 1, 0x83, 3]);
//! # Ok::<(), Error>(())
//! ```

use core::fmt;

use fictionet_codec::{Flaw, layout};

/// The TCP port Modbus/TCP servers listen on.
pub const PORT: u16 = 502;
/// The longest PDU (function code and data) a frame may carry.
pub const MAX_PDU: usize = 253;
/// The length of the MBAP header, before the PDU.
pub const HEADER_LEN: usize = 7;
/// The longest frame: the header and the longest PDU.
pub const MAX_FRAME: usize = HEADER_LEN + MAX_PDU;

/// Function codes this module reads and writes.
pub mod function {
    #![allow(missing_docs)]
    pub const READ_COILS: u8 = 0x01;
    pub const READ_DISCRETE_INPUTS: u8 = 0x02;
    pub const READ_HOLDING_REGISTERS: u8 = 0x03;
    pub const READ_INPUT_REGISTERS: u8 = 0x04;
    pub const WRITE_SINGLE_COIL: u8 = 0x05;
    pub const WRITE_SINGLE_REGISTER: u8 = 0x06;
    pub const WRITE_MULTIPLE_COILS: u8 = 0x0f;
    pub const WRITE_MULTIPLE_REGISTERS: u8 = 0x10;
    /// The encapsulated interface transport, which carries an MEI type.
    pub const ENCAPSULATED_INTERFACE: u8 = 0x2b;
    /// The MEI type of read device identification, under function 43.
    pub const MEI_DEVICE_IDENTIFICATION: u8 = 0x0e;
    /// Added to a function code in the response to say it failed.
    pub const EXCEPTION_FLAG: u8 = 0x80;
}

/// The most coils or discrete inputs one read may ask for.
pub const MAX_READ_BITS: u16 = 2000;
/// The most registers one read may ask for.
pub const MAX_READ_REGISTERS: u16 = 125;
/// The most coils one write may set.
pub const MAX_WRITE_BITS: u16 = 1968;
/// The most registers one write may set.
pub const MAX_WRITE_REGISTERS: u16 = 123;
/// The most bytes of coils or registers one response to a read carries.
pub const MAX_READ_BYTES: u8 = 250;

/// The value that switches a coil on, in a write of one coil.
pub const COIL_ON: u16 = 0xff00;
/// The value that switches a coil off, in a write of one coil.
pub const COIL_OFF: u16 = 0x0000;

/// Why bytes are not a Modbus/TCP frame, request or response, or why a
/// value cannot be written as one. After an error in a frame's header the
/// connection holds no more frames a reader can find, and a real server
/// closes it. An error in a request has an [`Exception`] to answer with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The protocol identifier was not 0, so this is not Modbus.
    Protocol,
    /// The length field was below 2 (a unit and a function code) or above
    /// what a frame may hold.
    Length,
    /// A quantity of 0, or of more than the function allows.
    Quantity,
    /// A range of addresses that runs past the last one, 65535.
    Address,
    /// A byte count that does not match the quantity it goes with, or that
    /// a response may not have.
    Count,
    /// A value outside the ones the specification gives it: a coil that is
    /// neither on nor off, a Read Device ID code outside 1 to 4, a
    /// conformity level, a more follows byte, or a next object without
    /// more to follow.
    Value,
    /// The bytes do not have the shape of the message.
    Shape(Flaw),
}

impl Error {
    /// The exception a server answers a request with after this error, or
    /// `None` for an error in the frame around it, which has no answer. A
    /// range past the last address is [`Exception::IllegalDataAddress`].
    /// Everything else wrong with a request is
    /// [`Exception::IllegalDataValue`].
    pub const fn exception(self) -> Option<Exception> {
        match self {
            Error::Protocol | Error::Length => None,
            Error::Address => Some(Exception::IllegalDataAddress),
            Error::Quantity | Error::Count | Error::Value | Error::Shape(_) => {
                Some(Exception::IllegalDataValue)
            }
        }
    }
}

impl From<Flaw> for Error {
    fn from(flaw: Flaw) -> Error {
        Error::Shape(flaw)
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Protocol => f.write_str("a protocol identifier other than 0 (Modbus)"),
            Error::Length => f.write_str("a length field outside 2..=254"),
            Error::Quantity => f.write_str("a quantity outside what the function allows"),
            Error::Address => f.write_str("a range of addresses past 65535"),
            Error::Count => f.write_str("a byte count that does not match its quantity"),
            Error::Value => f.write_str("a value the specification does not allow"),
            Error::Shape(flaw) => flaw.fmt(f),
        }
    }
}

impl core::error::Error for Error {}

/// Why a server refused a request: the exception code of its response.
/// Two exceptions are equal when their codes are, so `Other(1)` equals
/// `IllegalFunction`, as it reads back.
#[derive(Clone, Copy, Debug, Eq)]
pub enum Exception {
    /// The server does not support this function.
    IllegalFunction,
    /// An address, or an address plus quantity, is outside what the server
    /// has.
    IllegalDataAddress,
    /// A value in the request is not allowed, such as a quantity out of
    /// range or a byte count that does not match.
    IllegalDataValue,
    /// The server failed while doing what was asked.
    ServerDeviceFailure,
    /// The server accepted the request and will take a long time.
    Acknowledge,
    /// The server is busy; try later.
    ServerDeviceBusy,
    /// A gateway could not reach the device the unit identifier names.
    GatewayPathUnavailable,
    /// The device behind a gateway did not answer.
    GatewayTargetFailedToRespond,
    /// Any other code.
    Other(u8),
}

impl Exception {
    /// The exception code's number.
    pub const fn code(self) -> u8 {
        match self {
            Exception::IllegalFunction => 0x01,
            Exception::IllegalDataAddress => 0x02,
            Exception::IllegalDataValue => 0x03,
            Exception::ServerDeviceFailure => 0x04,
            Exception::Acknowledge => 0x05,
            Exception::ServerDeviceBusy => 0x06,
            Exception::GatewayPathUnavailable => 0x0a,
            Exception::GatewayTargetFailedToRespond => 0x0b,
            Exception::Other(c) => c,
        }
    }

    /// The exception for code `c`.
    pub const fn from_code(c: u8) -> Exception {
        match c {
            0x01 => Exception::IllegalFunction,
            0x02 => Exception::IllegalDataAddress,
            0x03 => Exception::IllegalDataValue,
            0x04 => Exception::ServerDeviceFailure,
            0x05 => Exception::Acknowledge,
            0x06 => Exception::ServerDeviceBusy,
            0x0a => Exception::GatewayPathUnavailable,
            0x0b => Exception::GatewayTargetFailedToRespond,
            c => Exception::Other(c),
        }
    }
}

impl PartialEq for Exception {
    fn eq(&self, other: &Exception) -> bool {
        self.code() == other.code()
    }
}

impl fmt::Display for Exception {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Exception::IllegalFunction => f.write_str("illegal function"),
            Exception::IllegalDataAddress => f.write_str("illegal data address"),
            Exception::IllegalDataValue => f.write_str("illegal data value"),
            Exception::ServerDeviceFailure => f.write_str("server device failure"),
            Exception::Acknowledge => f.write_str("acknowledge"),
            Exception::ServerDeviceBusy => f.write_str("server device busy"),
            Exception::GatewayPathUnavailable => f.write_str("gateway path unavailable"),
            Exception::GatewayTargetFailedToRespond => {
                f.write_str("gateway target device failed to respond")
            }
            Exception::Other(c) => write!(f, "exception code {c}"),
        }
    }
}

impl core::error::Error for Exception {}

/// Whether `quantity` addresses from `address` on end at or before the
/// last address, 65535.
const fn in_range(address: u16, quantity: u16) -> bool {
    address as u32 + quantity as u32 <= 0x1_0000
}

layout! {
    /// One Modbus/TCP frame: the MBAP header's fields and the PDU it
    /// carries. The header's length is worked out from the PDU, so it is
    /// not kept.
    pub struct Frame else Error {
        /// Chosen by the client and copied into the reply, so it can match
        /// replies to requests.
        transaction: u16 be,
        /// The protocol identifier, which is always 0.
        protocol: u16 be where (0, else Error::Protocol),
        length: u16 be where (2..=254, else Error::Length) covers {
            /// The unit identifier: which device behind a gateway the
            /// frame is for. A device on its own usually ignores it.
            unit: u8,
            /// The function code and its data: 1 to [`MAX_PDU`] bytes,
            /// read as a [`Request`] or a [`Response`].
            pdu: bytes,
        },
    }
}

layout! {
    /// Functions 1 and 2: read `quantity` coils or discrete inputs from
    /// `address`.
    pub struct ReadBits else Error {
        address: u16 be,
        quantity: u16 be where (1..=MAX_READ_BITS, else Error::Quantity)
            where { in_range(address, quantity), else Error::Address },
    }
}

layout! {
    /// Functions 3 and 4: read `quantity` holding or input registers from
    /// `address`.
    pub struct ReadRegisters else Error {
        address: u16 be,
        quantity: u16 be where (1..=MAX_READ_REGISTERS, else Error::Quantity)
            where { in_range(address, quantity), else Error::Address },
    }
}

layout! {
    /// Function 5, and its response, which echoes it: switch the coil at
    /// `address` on ([`COIL_ON`]) or off ([`COIL_OFF`]).
    pub struct WriteCoil else Error {
        address: u16 be,
        value: u16 be where (COIL_ON | COIL_OFF, else Error::Value),
    }
}

layout! {
    /// Function 6, and its response, which echoes it: set the holding
    /// register at `address`.
    pub struct WriteRegister {
        address: u16 be,
        value: u16 be,
    }
}

layout! {
    /// Function 15: set `quantity` coils from `address`. The coils are
    /// packed eight to a byte, the first in the lowest bit of the first
    /// byte.
    pub struct WriteCoils else Error {
        address: u16 be,
        quantity: u16 be where (1..=MAX_WRITE_BITS, else Error::Quantity)
            where { in_range(address, quantity), else Error::Address },
        count: u8 where { count as u16 == quantity.div_ceil(8), else Error::Count } covers {
            values: bytes,
        },
    }
}

layout! {
    /// Function 16: set `quantity` holding registers from `address`.
    pub struct WriteRegisters else Error {
        address: u16 be,
        quantity: u16 be where (1..=MAX_WRITE_REGISTERS, else Error::Quantity)
            where { in_range(address, quantity), else Error::Address },
        count: u8 where { count as u32 == 2 * quantity as u32, else Error::Count } covers {
            values: list(u16 be; quantity),
        },
    }
}

layout! {
    /// Function 43, MEI type 14: read the device identification objects
    /// that `code` names (1 basic, 2 regular, 3 extended, 4 the one
    /// object), starting at `object`.
    pub struct ReadDeviceId else Error {
        code: u8 where (1..=4, else Error::Value),
        object: u8,
    }
}

layout! {
    /// What function 43 asks for, by its MEI type.
    pub enum Encapsulated: u8 else Error {
        /// MEI type 14: read device identification.
        DeviceIdentification(ReadDeviceId) = 0x0e,
        _ => Other(bytes),
    }
}

layout! {
    /// A request: what a client asks a server to do, read from a PDU.
    /// Whether an address exists is the server's business. A function
    /// code this module does not read, 0 and one with the exception flag
    /// among them, is `Other`, which a server answers with
    /// [`Exception::IllegalFunction`].
    pub enum Request: u8 else Error {
        ReadCoils(ReadBits) = 0x01,
        ReadDiscreteInputs(ReadBits) = 0x02,
        ReadHoldingRegisters(ReadRegisters) = 0x03,
        ReadInputRegisters(ReadRegisters) = 0x04,
        WriteSingleCoil(WriteCoil) = 0x05,
        WriteSingleRegister(WriteRegister) = 0x06,
        WriteMultipleCoils(WriteCoils) = 0x0f,
        WriteMultipleRegisters(WriteRegisters) = 0x10,
        Encapsulated(Encapsulated) = 0x2b,
        _ => Other(bytes),
    }
}

layout! {
    /// The response to functions 1 and 2: the coils or inputs read, packed
    /// eight to a byte, the first in the lowest bit of the first byte. It
    /// does not say how many were asked for: the bits past that are
    /// padding, which the specification fills with zeros.
    pub struct Bits else Error {
        count: u8 where (1..=MAX_READ_BYTES, else Error::Count) covers {
            status: bytes,
        },
    }
}

layout! {
    /// The response to functions 3 and 4: the registers read.
    pub struct Registers else Error {
        count: u8 where (2..=MAX_READ_BYTES, else Error::Count)
            where { count.is_multiple_of(2), else Error::Count }
        covers {
            values: list(u16 be),
        },
    }
}

layout! {
    /// The response to function 15: where the write started and how many
    /// coils it set.
    pub struct WroteCoils else Error {
        address: u16 be,
        quantity: u16 be where (1..=MAX_WRITE_BITS, else Error::Quantity)
            where { in_range(address, quantity), else Error::Address },
    }
}

layout! {
    /// The response to function 16: where the write started and how many
    /// registers it set.
    pub struct WroteRegisters else Error {
        address: u16 be,
        quantity: u16 be where (1..=MAX_WRITE_REGISTERS, else Error::Quantity)
            where { in_range(address, quantity), else Error::Address },
    }
}

layout! {
    /// One device identification object: its id and its value. The
    /// specification names ids 0 to 6 (vendor name, product code, revision,
    /// vendor URL, product name, model name, user application name) and
    /// makes ids up to 0x7F ASCII text.
    pub struct Object {
        id: u8,
        value: bytes(u8),
    }
}

layout! {
    /// The response to function 43, MEI type 14: the device identification
    /// objects read.
    pub struct DeviceIdentification else Error {
        /// The code of the request it answers.
        code: u8 where (1..=4, else Error::Value),
        /// The device's conformity level: 1, 2 or 3 for the highest
        /// category of objects it has, plus 0x80 if it also answers a
        /// request for one object.
        conformity: u8 where (0x01..=0x03 | 0x81..=0x83, else Error::Value),
        /// 0xFF when the objects asked for did not fit this response, 0
        /// otherwise.
        more_follows: u8 where (0x00 | 0xff, else Error::Value),
        /// The object the next request starts at, when more follow.
        next_object: u8 where { more_follows == 0xff || next_object == 0, else Error::Value },
        /// How many objects this response carries.
        count: u8,
        objects: list(Object; count),
    }
}

layout! {
    /// What function 43 answers, by its MEI type.
    pub enum EncapsulatedReply: u8 else Error {
        /// MEI type 14: read device identification.
        DeviceIdentification(DeviceIdentification) = 0x0e,
        _ => Other(bytes),
    }
}

layout! {
    /// A response: what a server answers, read from a PDU. An exception
    /// holds the function code it answers, without the exception flag, and
    /// the exception's code, which [`Exception::from_code`] reads.
    pub enum Response: u8 else Error {
        ReadCoils(Bits) = 0x01,
        ReadDiscreteInputs(Bits) = 0x02,
        ReadHoldingRegisters(Registers) = 0x03,
        ReadInputRegisters(Registers) = 0x04,
        WriteSingleCoil(WriteCoil) = 0x05,
        WriteSingleRegister(WriteRegister) = 0x06,
        WriteMultipleCoils(WroteCoils) = 0x0f,
        WriteMultipleRegisters(WroteRegisters) = 0x10,
        Encapsulated(EncapsulatedReply) = 0x2b,
        _ & 0x80 => Exception(u8),
        _ => Other(bytes),
    }
}

#[cfg(test)]
mod tests {
    use core::fmt::Debug;
    use std::vec::Vec;

    use fictionet_codec::layout::{Layout, List};
    use fictionet_codec::parse::Span;
    use fictionet_codec::{Fed, Parse};
    use rmodbus::client::ModbusRequest;
    use rmodbus::server::ModbusFrame;
    use rmodbus::server::context::ModbusContext;
    use rmodbus::server::storage::ModbusStorageSmall;
    use rmodbus::{ModbusFrameBuf, ModbusProto};

    use super::*;
    use crate::drive::{Token, Varied, emit_in, run, same_however_cut};

    /// A message being built by hand, with the span of each payload put in
    /// it.
    #[derive(Default)]
    struct Wire(Vec<u8>);

    impl Wire {
        fn put(&mut self, bytes: &[u8]) -> Span {
            let start = self.0.len();
            self.0.extend_from_slice(bytes);
            Span {
                start,
                end: self.0.len(),
            }
        }

        fn be(&mut self, numbers: &[u16]) -> Span {
            let bytes: Vec<u8> = numbers.iter().flat_map(|n| n.to_be_bytes()).collect();
            self.put(&bytes)
        }
    }

    fn mark(value: impl Debug) -> Token {
        Token::Mark(format!("{value:?}"))
    }

    /// What the layout's parser finds in `wire`, read to its end, checked
    /// to be the same however the bytes are cut.
    fn found<L: Layout>(wire: &[u8]) -> Result<Vec<Token>, Error>
    where
        L::Value: Debug,
        L::Error: Into<Error>,
        <L::Parser as Parse>::Error: Debug + PartialEq,
    {
        same_however_cut(L::parser, wire, |_, _, value, _, tokens| {
            tokens.push(mark(value))
        })
        .map_err(|error| Into::<L::Error>::into(error).into())
    }

    fn marks<T: Debug>(values: &[T]) -> Result<Vec<Token>, Error> {
        Ok(values.iter().map(mark).collect())
    }

    /// The PDU in `bytes`, read as the engine reads one: fed whole, then
    /// told the input is over. Bytes left unused are a PDU too long for
    /// its function.
    fn pdu<L: Layout<Error = Error>>(bytes: &[u8]) -> Result<L::Value, Error> {
        let mut parser = L::parser();
        let (used, fed) = parser.feed(bytes).map_err(Into::into)?;
        let value = match fed {
            Fed::Last(value) => value,
            _ => parser.end().map_err(Into::into)?.ok_or(Flaw::Cut)?,
        };
        if used == bytes.len() {
            Ok(value)
        } else {
            Err(Flaw::Spare.into())
        }
    }

    /// The bytes the layout's emitter writes for `value`: the same into
    /// rooms of 1, 2, 7 and 4096 bytes.
    fn written<L: Layout>(value: &L::Value, bytes: &[u8]) -> Result<Vec<u8>, L::Error> {
        let whole = emit_in(L::emitter(value, bytes)?, 4096);
        for room in [1, 2, 7] {
            let Ok(emitter) = L::emitter(value, bytes) else {
                panic!("the value was written a moment ago");
            };
            assert_eq!(emit_in(emitter, room), whole, "rooms of {room}");
        }
        Ok(whole)
    }

    /// Checks one PDU built by hand both ways: the parser reads `value`
    /// from `wire` however it is cut, and the emitter writes `wire` from
    /// `value` in any room.
    fn both_ways<L: Layout<Error = Error>>(wire: &[u8], value: L::Value)
    where
        L::Value: Debug + PartialEq,
        <L::Parser as Parse>::Error: Debug + PartialEq,
    {
        assert_eq!(found::<L>(wire), marks(&[value]));
        assert_eq!(pdu::<L>(wire), Ok(value));
        assert_eq!(written::<L>(&value, wire), Ok(wire.to_vec()));
        assert_eq!(L::size(&value), wire.len());
    }

    /// A frame around `pdu`, built by hand.
    fn frame_of(transaction: u16, unit: u8, pdu: &[u8]) -> (Vec<u8>, Frame) {
        let mut wire = Wire::default();
        wire.be(&[transaction, 0, pdu.len() as u16 + 1]);
        wire.put(&[unit]);
        let pdu = wire.put(pdu);
        let frame = Frame {
            transaction,
            protocol: 0,
            unit,
            pdu,
        };
        (wire.0, frame)
    }

    /// Requests built by hand, a few of each function: the PDU's bytes and
    /// the value they are.
    fn requests() -> Vec<(Vec<u8>, Request)> {
        let mut all = Vec::new();
        for (address, quantity) in [(0u16, 1u16), (0x1234, 2000), (65535, 1), (63536, 2000)] {
            let read = ReadBits { address, quantity };
            for (code, request) in [
                (function::READ_COILS, Request::ReadCoils(read)),
                (
                    function::READ_DISCRETE_INPUTS,
                    Request::ReadDiscreteInputs(read),
                ),
            ] {
                let mut wire = Wire::default();
                wire.put(&[code]);
                wire.be(&[address, quantity]);
                all.push((wire.0, request));
            }
        }
        for (address, quantity) in [(0u16, 1u16), (0xbeef, 125), (65535, 1), (65411, 125)] {
            let read = ReadRegisters { address, quantity };
            for (code, request) in [
                (
                    function::READ_HOLDING_REGISTERS,
                    Request::ReadHoldingRegisters(read),
                ),
                (
                    function::READ_INPUT_REGISTERS,
                    Request::ReadInputRegisters(read),
                ),
            ] {
                let mut wire = Wire::default();
                wire.put(&[code]);
                wire.be(&[address, quantity]);
                all.push((wire.0, request));
            }
        }
        for (address, value) in [(0u16, COIL_ON), (9, COIL_OFF), (65535, COIL_ON)] {
            let mut wire = Wire::default();
            wire.put(&[function::WRITE_SINGLE_COIL]);
            wire.be(&[address, value]);
            let write = WriteCoil { address, value };
            all.push((wire.0, Request::WriteSingleCoil(write)));
        }
        for (address, value) in [(0u16, 0u16), (0x0102, 0xa55a), (65535, 65535)] {
            let mut wire = Wire::default();
            wire.put(&[function::WRITE_SINGLE_REGISTER]);
            wire.be(&[address, value]);
            let write = WriteRegister { address, value };
            all.push((wire.0, Request::WriteSingleRegister(write)));
        }
        let mut varied = Varied(41);
        for (address, quantity) in [(0u16, 1u16), (7, 8), (300, 9), (10, 1968)] {
            let packed = varied.bytes(usize::from(quantity).div_ceil(8));
            let mut wire = Wire::default();
            wire.put(&[function::WRITE_MULTIPLE_COILS]);
            wire.be(&[address, quantity]);
            wire.put(&[packed.len() as u8]);
            let values = wire.put(&packed);
            let write = WriteCoils {
                address,
                quantity,
                values,
            };
            all.push((wire.0, Request::WriteMultipleCoils(write)));
        }
        for (address, quantity) in [(0u16, 1u16), (40000, 3), (65413, 123)] {
            let numbers: Vec<u16> = (0..quantity).map(|_| varied.next() as u16).collect();
            let mut wire = Wire::default();
            wire.put(&[function::WRITE_MULTIPLE_REGISTERS]);
            wire.be(&[address, quantity]);
            wire.put(&[2 * quantity as u8]);
            let values = List::new(wire.be(&numbers), usize::from(quantity));
            let write = WriteRegisters {
                address,
                quantity,
                values,
            };
            all.push((wire.0, Request::WriteMultipleRegisters(write)));
        }
        for (code, object) in [(1u8, 0u8), (2, 3), (3, 0x80), (4, 6)] {
            let wire = vec![
                function::ENCAPSULATED_INTERFACE,
                function::MEI_DEVICE_IDENTIFICATION,
                code,
                object,
            ];
            let read = Encapsulated::DeviceIdentification(ReadDeviceId { code, object });
            all.push((wire, Request::Encapsulated(read)));
        }
        // Function 43 with another MEI type, and other functions.
        let mut wire = Wire::default();
        wire.put(&[function::ENCAPSULATED_INTERFACE, 0x0d]);
        let rest = wire.put(&[1, 2, 3]);
        let other = Encapsulated::Other(0x0d, rest);
        all.push((wire.0, Request::Encapsulated(other)));
        for (code, length) in [
            (0x07u8, 0usize),
            (0x16, 6),
            (0x00, 2),
            (0x91, 3),
            (0x41, 252),
        ] {
            let mut wire = Wire::default();
            wire.put(&[code]);
            let rest = wire.put(&varied.bytes(length));
            all.push((wire.0, Request::Other(code, rest)));
        }
        all
    }

    /// Responses built by hand, a few of each function: the PDU's bytes
    /// and the value they are.
    fn responses() -> Vec<(Vec<u8>, Response)> {
        let mut all = Vec::new();
        let mut varied = Varied(42);
        for length in [1usize, 2, 250] {
            let packed = varied.bytes(length);
            for code in [function::READ_COILS, function::READ_DISCRETE_INPUTS] {
                let mut wire = Wire::default();
                wire.put(&[code, length as u8]);
                let bits = Bits {
                    status: wire.put(&packed),
                };
                let response = if code == function::READ_COILS {
                    Response::ReadCoils(bits)
                } else {
                    Response::ReadDiscreteInputs(bits)
                };
                all.push((wire.0, response));
            }
        }
        for quantity in [1usize, 2, 125] {
            let numbers: Vec<u16> = (0..quantity).map(|_| varied.next() as u16).collect();
            for code in [
                function::READ_HOLDING_REGISTERS,
                function::READ_INPUT_REGISTERS,
            ] {
                let mut wire = Wire::default();
                wire.put(&[code, 2 * quantity as u8]);
                let registers = Registers {
                    values: List::new(wire.be(&numbers), quantity),
                };
                let response = if code == function::READ_HOLDING_REGISTERS {
                    Response::ReadHoldingRegisters(registers)
                } else {
                    Response::ReadInputRegisters(registers)
                };
                all.push((wire.0, response));
            }
        }
        for (address, value) in [(0u16, COIL_ON), (65535, COIL_OFF)] {
            let mut wire = Wire::default();
            wire.put(&[function::WRITE_SINGLE_COIL]);
            wire.be(&[address, value]);
            let write = WriteCoil { address, value };
            all.push((wire.0, Response::WriteSingleCoil(write)));
        }
        for (address, value) in [(0u16, 0u16), (0x0102, 0xa55a)] {
            let mut wire = Wire::default();
            wire.put(&[function::WRITE_SINGLE_REGISTER]);
            wire.be(&[address, value]);
            let write = WriteRegister { address, value };
            all.push((wire.0, Response::WriteSingleRegister(write)));
        }
        for (address, quantity) in [(0u16, 1u16), (63568, 1968)] {
            let mut wire = Wire::default();
            wire.put(&[function::WRITE_MULTIPLE_COILS]);
            wire.be(&[address, quantity]);
            let wrote = WroteCoils { address, quantity };
            all.push((wire.0, Response::WriteMultipleCoils(wrote)));
        }
        for (address, quantity) in [(0u16, 1u16), (65413, 123)] {
            let mut wire = Wire::default();
            wire.put(&[function::WRITE_MULTIPLE_REGISTERS]);
            wire.be(&[address, quantity]);
            let wrote = WroteRegisters { address, quantity };
            all.push((wire.0, Response::WriteMultipleRegisters(wrote)));
        }
        for (code, conformity, more, next, values) in [
            (
                1u8,
                0x01u8,
                0x00u8,
                0u8,
                &[&b"Fictionet"[..], b"PLC-1", b"1.0"][..],
            ),
            (2, 0x82, 0xff, 5, &[&b"https://example.test"[..], b""][..]),
            (4, 0x83, 0x00, 0, &[][..]),
        ] {
            let mut wire = Wire::default();
            wire.put(&[
                function::ENCAPSULATED_INTERFACE,
                function::MEI_DEVICE_IDENTIFICATION,
                code,
                conformity,
                more,
                next,
                values.len() as u8,
            ]);
            let start = wire.0.len();
            for (id, value) in values.iter().enumerate() {
                wire.put(&[id as u8, value.len() as u8]);
                wire.put(value);
            }
            let objects = Span {
                start,
                end: wire.0.len(),
            };
            let identification = DeviceIdentification {
                code,
                conformity,
                more_follows: more,
                next_object: next,
                count: values.len() as u8,
                objects: List::new(objects, values.len()),
            };
            let reply = EncapsulatedReply::DeviceIdentification(identification);
            all.push((wire.0, Response::Encapsulated(reply)));
        }
        let mut wire = Wire::default();
        wire.put(&[function::ENCAPSULATED_INTERFACE, 0x0d]);
        let rest = wire.put(&[9, 8]);
        let other = EncapsulatedReply::Other(0x0d, rest);
        all.push((wire.0, Response::Encapsulated(other)));
        for (code, exception) in [(0x01u8, 1u8), (0x10, 3), (0x2b, 0x0b), (0x7f, 0xee)] {
            let wire = vec![code | function::EXCEPTION_FLAG, exception];
            all.push((wire, Response::Exception(code, exception)));
        }
        for (code, length) in [(0x07u8, 1usize), (0x18, 40), (0x00, 0)] {
            let mut wire = Wire::default();
            wire.put(&[code]);
            let rest = wire.put(&varied.bytes(length));
            all.push((wire.0, Response::Other(code, rest)));
        }
        all
    }

    #[test]
    fn modbus_requests_read_and_write_back_as_built() {
        for (wire, request) in requests() {
            both_ways::<Request>(&wire, request);
        }
    }

    #[test]
    fn modbus_responses_read_and_write_back_as_built() {
        for (wire, response) in responses() {
            both_ways::<Response>(&wire, response);
        }
    }

    #[test]
    fn modbus_frames_read_and_write_back_as_built() {
        let mut varied = Varied(43);
        for length in [1usize, 2, 5, 100, MAX_PDU] {
            let pdu = varied.bytes(length);
            let (wire, frame) = frame_of(varied.next() as u16, varied.next() as u8, &pdu);
            assert_eq!(found::<Frame>(&wire), marks(&[frame]));
            assert_eq!(written::<Frame>(&frame, &wire), Ok(wire.clone()));
            assert_eq!(Frame::size(&frame), wire.len());
            assert_eq!(frame.pdu.of(&wire), Some(&pdu[..]));
        }
    }

    /// Every request and response built by hand, each in a frame, one
    /// after another: a long valid input.
    fn stream() -> (Vec<u8>, Vec<Frame>) {
        let mut bytes = Vec::new();
        let mut frames = Vec::new();
        let pdus = requests()
            .into_iter()
            .map(|(wire, _)| wire)
            .chain(responses().into_iter().map(|(wire, _)| wire));
        for (place, pdu) in pdus.enumerate() {
            let (wire, frame) = frame_of(place as u16 * 257, place as u8, &pdu);
            bytes.extend(wire);
            frames.push(frame);
        }
        (bytes, frames)
    }

    #[test]
    fn modbus_a_long_stream_split_at_every_position_gives_the_same_frames() {
        let (bytes, frames) = stream();
        assert_eq!(frames.len(), requests().len() + responses().len());
        assert!(bytes.len() > 2000, "{} bytes", bytes.len());
        assert_eq!(found::<Frame>(&bytes), marks(&frames));

        // Each frame's PDU, read from the stream by its span, is the
        // request or response it was built from, however it is cut.
        let asked = requests().len();
        let built = requests()
            .into_iter()
            .map(|(_, request)| mark(request))
            .chain(responses().into_iter().map(|(_, response)| mark(response)));
        let mut at = 0;
        for (place, (frame, built)) in frames.iter().zip(built).enumerate() {
            let pdu = frame.pdu.of(&bytes[at..]).expect("inside its frame");
            let read = if place < asked {
                found::<Request>(pdu)
            } else {
                found::<Response>(pdu)
            };
            assert_eq!(read, Ok(vec![built]), "frame {place}");
            at += Frame::size(frame);
        }
        assert_eq!(at, bytes.len());
    }

    #[test]
    fn modbus_each_length_and_count_is_the_size_of_what_it_describes() {
        // The frame's length: the unit and the PDU.
        let (bytes, frames) = stream();
        let mut at = 0;
        for frame in &frames {
            let wire = written::<Frame>(frame, &bytes[at..]).expect("a frame");
            let length = usize::from(u16::from_be_bytes([wire[4], wire[5]]));
            assert_eq!(length, wire.len() - 6);
            assert_eq!(length, 1 + frame.pdu.len());
            at += wire.len();
        }
        // The byte count of a write: the bytes of values after it, which
        // hold the quantity before it.
        for (wire, request) in requests() {
            let out = written::<Request>(&request, &wire).expect("a request");
            match request {
                Request::WriteMultipleCoils(write) => {
                    assert_eq!(usize::from(out[5]), out.len() - 6);
                    assert_eq!(usize::from(out[5]), write.values.len());
                    assert_eq!(usize::from(write.quantity).div_ceil(8), write.values.len());
                }
                Request::WriteMultipleRegisters(write) => {
                    assert_eq!(usize::from(out[5]), out.len() - 6);
                    assert_eq!(usize::from(write.quantity), write.values.count);
                    assert_eq!(write.values.items(&wire).count(), write.values.count);
                }
                _ => {}
            }
        }
        // The byte count of a read's response, and the object count and
        // object lengths of a device identification.
        for (wire, response) in responses() {
            let out = written::<Response>(&response, &wire).expect("a response");
            match response {
                Response::ReadCoils(bits) | Response::ReadDiscreteInputs(bits) => {
                    assert_eq!(usize::from(out[1]), out.len() - 2);
                    assert_eq!(usize::from(out[1]), bits.status.len());
                }
                Response::ReadHoldingRegisters(registers)
                | Response::ReadInputRegisters(registers) => {
                    assert_eq!(usize::from(out[1]), out.len() - 2);
                    assert_eq!(usize::from(out[1]), 2 * registers.values.count);
                    let read: Vec<u16> = registers.values.items(&wire).collect();
                    assert_eq!(read.len(), registers.values.count);
                }
                Response::Encapsulated(EncapsulatedReply::DeviceIdentification(found)) => {
                    assert_eq!(usize::from(out[6]), found.objects.count);
                    let mut total = 0;
                    for object in found.objects.items(&wire) {
                        let value = object.value.of(&wire).expect("in the PDU");
                        // The length byte before each value.
                        assert_eq!(usize::from(wire[object.value.start - 1]), value.len());
                        total += 2 + value.len();
                    }
                    assert_eq!(total, found.objects.span.len());
                }
                _ => {}
            }
        }
    }

    #[test]
    fn modbus_the_function_codes_are_the_ones_the_specification_names() {
        for (wire, request) in requests() {
            let code = match request {
                Request::ReadCoils(_) => function::READ_COILS,
                Request::ReadDiscreteInputs(_) => function::READ_DISCRETE_INPUTS,
                Request::ReadHoldingRegisters(_) => function::READ_HOLDING_REGISTERS,
                Request::ReadInputRegisters(_) => function::READ_INPUT_REGISTERS,
                Request::WriteSingleCoil(_) => function::WRITE_SINGLE_COIL,
                Request::WriteSingleRegister(_) => function::WRITE_SINGLE_REGISTER,
                Request::WriteMultipleCoils(_) => function::WRITE_MULTIPLE_COILS,
                Request::WriteMultipleRegisters(_) => function::WRITE_MULTIPLE_REGISTERS,
                Request::Encapsulated(_) => function::ENCAPSULATED_INTERFACE,
                Request::Other(code, _) => code,
            };
            assert_eq!(
                written::<Request>(&request, &wire).map(|out| out[0]),
                Ok(code)
            );
        }
    }

    /// A PDU of `code` and the numbers after it.
    fn numbers(code: u8, numbers: &[u16]) -> Vec<u8> {
        let mut wire = Wire::default();
        wire.put(&[code]);
        wire.be(numbers);
        wire.0
    }

    #[test]
    fn modbus_the_protocol_identifier_is_zero() {
        let (mut wire, frame) = frame_of(1, 2, &[3, 0, 0, 0, 1]);
        wire[3] = 1;
        assert_eq!(found::<Frame>(&wire), Err(Error::Protocol));
        // Refused at the identifier's last byte, before the length.
        assert_eq!(Frame::parser().feed(&wire[..4]), Err(Error::Protocol));
        let other = Frame {
            protocol: 1,
            ..frame
        };
        assert_eq!(Frame::emitter(&other, &wire).err(), Some(Error::Protocol));
    }

    #[test]
    fn modbus_a_frame_length_is_two_to_254_and_refused_at_the_length() {
        let pdu = [0u8; 300];
        for (length, allowed) in [
            (0u16, false),
            (1, false),
            (2, true),
            (254, true),
            (255, false),
        ] {
            let mut wire = Wire::default();
            wire.be(&[9, 0, length]);
            wire.put(&pdu[..usize::from(length)]);
            // The six bytes of the header up to the length decide it.
            let header = Frame::parser().feed(&wire.0[..6]);
            if allowed {
                assert_eq!(header, Ok((6, Fed::Nothing)));
                assert!(found::<Frame>(&wire.0).is_ok());
            } else {
                assert_eq!(header, Err(Error::Length));
            }
        }
        // A PDU of no bytes, or of more than 253, is not written.
        let (wire, frame) = frame_of(1, 2, &pdu[..MAX_PDU]);
        for (pdu, allowed) in [(0, false), (1, true), (MAX_PDU, true), (MAX_PDU + 1, false)] {
            let frame = Frame {
                pdu: Span { start: 0, end: pdu },
                ..frame
            };
            let made = Frame::emitter(&frame, &[0; 300]).map(|_| ());
            assert_eq!(made, if allowed { Ok(()) } else { Err(Error::Length) });
        }
        assert_eq!(wire.len(), MAX_FRAME);
    }

    #[test]
    fn modbus_a_quantity_is_one_to_the_most_its_function_allows() {
        for (code, most) in [
            (function::READ_COILS, MAX_READ_BITS),
            (function::READ_DISCRETE_INPUTS, MAX_READ_BITS),
            (function::READ_HOLDING_REGISTERS, MAX_READ_REGISTERS),
            (function::READ_INPUT_REGISTERS, MAX_READ_REGISTERS),
        ] {
            for (quantity, allowed) in [(0, false), (1, true), (most, true), (most + 1, false)] {
                let read = pdu::<Request>(&numbers(code, &[0, quantity])).map(|_| ());
                assert_eq!(
                    read,
                    if allowed {
                        Ok(())
                    } else {
                        Err(Error::Quantity)
                    }
                );
            }
        }
        for (code, most) in [
            (function::WRITE_MULTIPLE_COILS, MAX_WRITE_BITS),
            (function::WRITE_MULTIPLE_REGISTERS, MAX_WRITE_REGISTERS),
        ] {
            for quantity in [0, most + 1] {
                // Refused at the quantity: no byte count has been read.
                let wire = numbers(code, &[0, quantity]);
                assert_eq!(Request::parser().feed(&wire), Err(Error::Quantity));
                assert_eq!(pdu::<Response>(&wire), Err(Error::Quantity));
            }
            assert!(pdu::<Response>(&numbers(code, &[0, most])).is_ok());
        }
    }

    #[test]
    fn modbus_a_range_ends_at_or_before_the_last_address() {
        for code in [
            function::READ_COILS,
            function::READ_HOLDING_REGISTERS,
            function::WRITE_MULTIPLE_COILS,
            function::WRITE_MULTIPLE_REGISTERS,
        ] {
            for (address, quantity, allowed) in [
                (65535u16, 1u16, true),
                (65535, 2, false),
                (65436, 100, true),
                (65437, 100, false),
            ] {
                let read = match Request::parser().feed(&numbers(code, &[address, quantity])) {
                    Err(error) => Err(error),
                    Ok(_) => Ok(()),
                };
                assert_eq!(read, if allowed { Ok(()) } else { Err(Error::Address) });
            }
        }
        assert_eq!(
            Error::Address.exception(),
            Some(Exception::IllegalDataAddress)
        );
    }

    #[test]
    fn modbus_a_single_coil_is_on_or_off() {
        for (value, allowed) in [
            (COIL_ON, true),
            (COIL_OFF, true),
            (1, false),
            (0xff01, false),
        ] {
            let wire = numbers(function::WRITE_SINGLE_COIL, &[5, value]);
            for read in [
                pdu::<Request>(&wire).map(|_| ()),
                pdu::<Response>(&wire).map(|_| ()),
            ] {
                assert_eq!(read, if allowed { Ok(()) } else { Err(Error::Value) });
            }
            let write = WriteCoil { address: 5, value };
            assert_eq!(WriteCoil::emitter(&write, &[]).is_ok(), allowed);
        }
    }

    #[test]
    fn modbus_a_byte_count_matches_its_quantity_and_is_refused_at_the_count() {
        // Ten coils take two bytes, and three registers six.
        for (code, quantity, right) in [
            (function::WRITE_MULTIPLE_COILS, 10u16, 2u8),
            (function::WRITE_MULTIPLE_REGISTERS, 3, 6),
        ] {
            for count in [right - 1, right, right + 1] {
                let mut wire = numbers(code, &[0, quantity]);
                wire.push(count);
                // The count is the sixth byte: nothing after it is read.
                let at_count = Request::parser().feed(&wire);
                wire.extend(vec![0; usize::from(count)]);
                if count == right {
                    assert_eq!(at_count, Ok((6, Fed::Nothing)));
                    assert!(pdu::<Request>(&wire).is_ok());
                } else {
                    assert_eq!(at_count, Err(Error::Count));
                    assert_eq!(found::<Request>(&wire), Err(Error::Count));
                }
            }
        }
        // The values after a right count must fill it: no fewer, no more.
        let mut wire = numbers(function::WRITE_MULTIPLE_REGISTERS, &[0, 2]);
        wire.extend([4, 0, 1, 0, 2]);
        assert!(pdu::<Request>(&wire).is_ok());
        assert_eq!(
            pdu::<Request>(&wire[..wire.len() - 1]),
            Err(Flaw::Cut.into())
        );
        wire.push(0);
        assert_eq!(pdu::<Request>(&wire), Err(Flaw::Spare.into()));
    }

    #[test]
    fn modbus_a_read_response_carries_one_to_250_bytes_and_whole_registers() {
        for (count, bits, registers) in [
            (0u8, false, false),
            (1, true, false),
            (2, true, true),
            (249, true, false),
            (250, true, true),
            (251, false, false),
            (252, false, false),
        ] {
            let mut wire = vec![function::READ_COILS, count];
            wire.extend(vec![0; usize::from(count)]);
            assert_eq!(
                pdu::<Response>(&wire).is_ok(),
                bits,
                "{count} bytes of coils"
            );
            assert_eq!(
                Response::parser().feed(&wire[..2]).err(),
                (!bits).then_some(Error::Count)
            );
            wire[0] = function::READ_HOLDING_REGISTERS;
            assert_eq!(
                pdu::<Response>(&wire).is_ok(),
                registers,
                "{count} bytes of registers"
            );
            assert_eq!(
                Response::parser().feed(&wire[..2]).err(),
                (!registers).then_some(Error::Count)
            );
        }
    }

    #[test]
    fn modbus_device_identification_values_are_the_ones_the_specification_lists() {
        let head = [
            function::ENCAPSULATED_INTERFACE,
            function::MEI_DEVICE_IDENTIFICATION,
        ];
        // The request's Read Device ID code is 1 to 4.
        for (code, allowed) in [(0u8, false), (1, true), (4, true), (5, false)] {
            let wire = [head[0], head[1], code, 0];
            assert_eq!(pdu::<Request>(&wire).is_ok(), allowed);
            assert_eq!(
                Request::parser().feed(&wire[..3]).err(),
                (!allowed).then_some(Error::Value)
            );
        }
        // The response: code, conformity level, more follows, next object.
        let good = [head[0], head[1], 1, 0x81, 0xff, 3, 0];
        assert!(pdu::<Response>(&good).is_ok());
        for (place, value) in [
            (2usize, 0u8),
            (2, 5),
            (3, 0x00),
            (3, 0x04),
            (3, 0x80),
            (4, 1),
        ] {
            let mut wire = good;
            wire[place] = value;
            // Refused at the byte that breaks the rule.
            assert_eq!(
                Response::parser().feed(&wire[..=place]),
                Err(Error::Value),
                "byte {place} of {wire:?}"
            );
        }
        // A next object without more to follow.
        let wire = [head[0], head[1], 1, 0x81, 0x00, 3, 0];
        assert_eq!(found::<Response>(&wire), Err(Error::Value));
        // The object count is the count of objects that follow.
        let short = [head[0], head[1], 1, 0x01, 0, 0, 2, 0, 1, b'a'];
        assert_eq!(pdu::<Response>(&short), Err(Flaw::Cut.into()));
    }

    #[test]
    fn modbus_an_exception_is_its_function_with_the_top_bit_set() {
        for code in 0..=0x7fu8 {
            for exception in [1u8, 2, 3, 4, 5, 6, 0x0a, 0x0b, 0x55] {
                let wire = [code | function::EXCEPTION_FLAG, exception];
                assert_eq!(
                    pdu::<Response>(&wire),
                    Ok(Response::Exception(code, exception))
                );
                let kind = Exception::from_code(exception);
                assert_eq!(kind.code(), exception);
                assert_eq!(kind, Exception::Other(exception));
            }
        }
        // A function code with the flag already set is not written as an
        // exception, and an exception has exactly one byte after its code.
        let flagged = Response::Exception(0x83, 1);
        assert_eq!(
            Response::emitter(&flagged, &[]).err(),
            Some(Error::Shape(Flaw::Tag))
        );
        assert_eq!(pdu::<Response>(&[0x83]), Err(Flaw::Cut.into()));
        assert_eq!(pdu::<Response>(&[0x83, 1, 2]), Err(Flaw::Spare.into()));
    }

    #[test]
    fn modbus_every_error_in_a_request_names_the_exception_to_answer() {
        // A bad request of each kind, and the exception a server sends.
        for (wire, exception) in [
            (numbers(1, &[0, 0]), Exception::IllegalDataValue),
            (numbers(3, &[65535, 2]), Exception::IllegalDataAddress),
            (numbers(5, &[0, 7]), Exception::IllegalDataValue),
            (
                vec![16, 0, 0, 0, 1, 3, 0, 0, 0],
                Exception::IllegalDataValue,
            ),
            (vec![3, 0, 0, 0], Exception::IllegalDataValue),
            (vec![6, 0, 0, 0, 0, 0], Exception::IllegalDataValue),
            (vec![43, 14, 9, 0], Exception::IllegalDataValue),
        ] {
            let error = pdu::<Request>(&wire).expect_err("a bad request");
            assert_eq!(error.exception(), Some(exception), "{wire:?}");
        }
        // An error in the frame around a request has no answer.
        assert_eq!(Error::Protocol.exception(), None);
        assert_eq!(Error::Length.exception(), None);
    }

    /// A frame written by `rmodbus`'s client.
    fn by_rmodbus(make: impl Fn(&mut ModbusRequest, &mut Vec<u8>)) -> Vec<u8> {
        let mut request = ModbusRequest::new_tcp_udp(9, 0x0bad);
        let mut out = Vec::new();
        make(&mut request, &mut out);
        out
    }

    /// What `rmodbus`'s server answers to `request`, over a device whose
    /// coil and holding register at each address are set from `varied`.
    fn answer_by_rmodbus(request: &[u8], context: &mut ModbusStorageSmall) -> Vec<u8> {
        let mut buffer: ModbusFrameBuf = [0; 256];
        buffer[..request.len()].copy_from_slice(request);
        let mut response = Vec::new();
        let mut frame = ModbusFrame::new(9, &buffer, ModbusProto::TcpUdp, &mut response);
        frame.parse().expect("rmodbus reads the request");
        if frame.processing_required {
            if frame.readonly {
                frame.process_read(context).expect("a read");
            } else {
                frame.process_write(context).expect("a write");
            }
        }
        assert!(frame.response_required);
        frame.finalize_response().expect("a response");
        response
    }

    #[test]
    fn modbus_agrees_with_rmodbus_on_requests_and_responses() {
        let mut varied = Varied(44);
        let mut context = ModbusStorageSmall::new();
        let coils: Vec<bool> = (0..64).map(|_| varied.next() & 1 == 1).collect();
        let holdings: Vec<u16> = (0..64).map(|_| varied.next() as u16).collect();
        context.set_coils_bulk(0, &coils).expect("coils");
        context.set_discretes_bulk(0, &coils).expect("inputs");
        context.set_holdings_bulk(0, &holdings).expect("registers");
        context.set_inputs_bulk(0, &holdings).expect("registers");

        let set: Vec<u16> = (0..5).map(|_| varied.next() as u16).collect();
        let switch: Vec<bool> = (0..11).map(|_| varied.next() & 1 == 1).collect();
        let mut packed = vec![0u8; 2];
        for (place, on) in switch.iter().enumerate() {
            packed[place / 8] |= u8::from(*on) << (place % 8);
        }
        let mut store = Wire::default();
        let set_span = store.be(&set);
        let packed_span = store.put(&packed);

        // Each request as this module writes it, and as rmodbus writes it.
        let read = ReadBits {
            address: 3,
            quantity: 19,
        };
        let registers = ReadRegisters {
            address: 7,
            quantity: 12,
        };
        let pairs: Vec<(Request, Vec<u8>)> = vec![
            (
                Request::ReadCoils(read),
                by_rmodbus(|r, out| r.generate_get_coils(3, 19, out).expect("coils")),
            ),
            (
                Request::ReadDiscreteInputs(read),
                by_rmodbus(|r, out| r.generate_get_discretes(3, 19, out).expect("inputs")),
            ),
            (
                Request::ReadHoldingRegisters(registers),
                by_rmodbus(|r, out| r.generate_get_holdings(7, 12, out).expect("holdings")),
            ),
            (
                Request::ReadInputRegisters(registers),
                by_rmodbus(|r, out| r.generate_get_inputs(7, 12, out).expect("inputs")),
            ),
            (
                Request::WriteSingleCoil(WriteCoil {
                    address: 20,
                    value: COIL_ON,
                }),
                by_rmodbus(|r, out| r.generate_set_coil(20, true, out).expect("coil")),
            ),
            (
                Request::WriteSingleRegister(WriteRegister {
                    address: 21,
                    value: 0xcafe,
                }),
                by_rmodbus(|r, out| r.generate_set_holding(21, 0xcafe, out).expect("holding")),
            ),
            (
                Request::WriteMultipleCoils(WriteCoils {
                    address: 30,
                    quantity: 11,
                    values: packed_span,
                }),
                by_rmodbus(|r, out| r.generate_set_coils_bulk(30, &switch, out).expect("coils")),
            ),
            (
                Request::WriteMultipleRegisters(WriteRegisters {
                    address: 40,
                    quantity: 5,
                    values: List::new(set_span, 5),
                }),
                by_rmodbus(|r, out| {
                    r.generate_set_holdings_bulk(40, &set, out)
                        .expect("holdings")
                }),
            ),
        ];
        for (request, theirs) in pairs {
            // The same bytes on the wire.
            let pdu_bytes = written::<Request>(&request, &store.0).expect("a request");
            let frame = Frame {
                transaction: 0x0bad,
                protocol: 0,
                unit: 9,
                pdu: Span {
                    start: 0,
                    end: pdu_bytes.len(),
                },
            };
            let ours = written::<Frame>(&frame, &pdu_bytes).expect("a frame");
            assert_eq!(ours, theirs, "{request:?}");

            // rmodbus's server answers it, and this module reads the
            // answer as what the device holds.
            let answer = answer_by_rmodbus(&ours, &mut context);
            let Ok(Some(Token::Mark(_))) =
                found::<Frame>(&answer).map(|frames| frames.into_iter().next())
            else {
                panic!("one frame");
            };
            let reply = run(
                &mut Frame::parser(),
                &[&answer],
                |_, _, frame, _, tokens| {
                    tokens.push(Token::Data(frame.pdu.of(&answer).expect("in it").to_vec()));
                },
            )
            .expect("a frame");
            let [Token::Data(reply)] = &reply[..] else {
                panic!("one PDU");
            };
            match (request, pdu::<Response>(reply).expect("a response")) {
                (Request::ReadCoils(asked), Response::ReadCoils(bits))
                | (Request::ReadDiscreteInputs(asked), Response::ReadDiscreteInputs(bits)) => {
                    let status = bits.status.of(reply).expect("in the PDU");
                    for place in 0..usize::from(asked.quantity) {
                        let on = status[place / 8] >> (place % 8) & 1 == 1;
                        assert_eq!(on, coils[usize::from(asked.address) + place]);
                    }
                }
                (Request::ReadHoldingRegisters(asked), Response::ReadHoldingRegisters(read))
                | (Request::ReadInputRegisters(asked), Response::ReadInputRegisters(read)) => {
                    let values: Vec<u16> = read.values.items(reply).collect();
                    let from = usize::from(asked.address);
                    assert_eq!(values, holdings[from..from + usize::from(asked.quantity)]);
                }
                (Request::WriteSingleCoil(asked), Response::WriteSingleCoil(echo)) => {
                    assert_eq!(asked, echo);
                    assert_eq!(context.get_coil(20), Ok(true));
                }
                (Request::WriteSingleRegister(asked), Response::WriteSingleRegister(echo)) => {
                    assert_eq!(asked, echo);
                    assert_eq!(context.get_holding(21), Ok(0xcafe));
                }
                (Request::WriteMultipleCoils(asked), Response::WriteMultipleCoils(wrote)) => {
                    assert_eq!(
                        (asked.address, asked.quantity),
                        (wrote.address, wrote.quantity)
                    );
                    let mut now = Vec::new();
                    context.get_coils_bulk(30, 11, &mut now).expect("coils");
                    assert_eq!(now, switch);
                }
                (
                    Request::WriteMultipleRegisters(asked),
                    Response::WriteMultipleRegisters(wrote),
                ) => {
                    assert_eq!(
                        (asked.address, asked.quantity),
                        (wrote.address, wrote.quantity)
                    );
                    let mut now = Vec::new();
                    context
                        .get_holdings_bulk(40, 5, &mut now)
                        .expect("holdings");
                    assert_eq!(now, set);
                }
                (request, response) => panic!("{response:?} does not answer {request:?}"),
            }
        }

        // A read past what the device has: rmodbus answers an exception,
        // which this module reads as one.
        let past = by_rmodbus(|r, out| r.generate_get_holdings(60000, 2, out).expect("holdings"));
        let answer = answer_by_rmodbus(&past, &mut context);
        assert_eq!(
            pdu::<Response>(&answer[7..]),
            Ok(Response::Exception(
                function::READ_HOLDING_REGISTERS,
                Exception::IllegalDataAddress.code()
            ))
        );
    }
}
